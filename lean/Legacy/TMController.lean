import Legacy.TMTrace

/-! Lowering the controller. A new batch can only load the old bank.
All sequences and tables are materialized. At a restart the old bit
offset is retained and the new width certificate is checked by Lean. -/
noncomputable section
namespace FixedPoint.TM
open Bits Tariff
variable {b : Size} {D : Band b} {n m i j q l : ℕ} {R : Ports}
    {h : Tape} {w : ℕ} {P : Ports → Type} {A : API}

def table (a : Batch b R n P) (r : fits R w) (g : b.H ≤ w)
    (limit : w*(n+1)^2 ≤ D.W j) (peak : j ≤ 32) (ptr : R ⊑ₚ Ref (D.W 32) h) :
    Build D h n j P := by
  induction a generalizing h with
  | scalar e =>
    let t := lower e r g ptr (le_trans (by gcongr;omega) (limit.trans (D.mono peak)))
    have u := (scalar e r g).up (le_trans (by gcongr;omega) limit)
    let p := Ref.here t.val t.same (fitsWord (by rw [t.same];exact u.up (D.mono peak)))
    exact ⟨Trace.write t,fun _ y => y ⟨Ref.shift h p,⟨u⟩⟩⟩
  | both _ _ f z =>
    let u := f (le_trans (by gcongr;omega) limit) ptr
    exact u.pair (z (le_trans (by gcongr;omega) limit) (fun a => u.tr.lift (ptr a)))
  | @many I inst n P _ y =>
    refine (Build.many (F:=P) (n:=n) (fun x _ f => y x ?_ (fun a => f (ptr a)))).pad
      (Nat.mul_le_mul_left _ (Nat.le_succ _))
    haveI : Nonempty I := ⟨x⟩
    have := Nat.le_mul_of_pos_left (n+1) (Fintype.card_pos (α:=I))
    exact le_trans (by gcongr;omega) limit
  | @weaken n P Q _ f z =>
    let c := z limit ptr
    have v : w ≤ D.W j := (Nat.le_mul_of_pos_right _ (by positivity)).trans limit
    exact ⟨c.tr,fun T y => f T (fun p => y ⟨c.tr.lift (ptr p),⟨(r p).up v⟩⟩) (c.emit T y)⟩
  | pad _ g z => exact (z (le_trans (by gcongr) limit) ptr).pad g

def Adapter (D : Band b) (A : API) :=
  ∀ {i j R P n q l}, A i j R P n q l → ∀ {h}, (R ⊑ₚ Bank D h i) → j ≤ 32 → Build D h n j P

def compile (a : Code b D A R n q l P i j)
    (api : Meets D A) (port : Adapter D A) (ptr : R ⊑ₚ Bank D h i) (peak : j ≤ 32) :
    Build D h n j P := by
  induction a generalizing h with
  | done f => exact ⟨.empty,fun T y => f T (fun p => y (ptr p))⟩
  | @buildBlock R i u P a cost =>
    exact table a (w:=D.W i) (fun p => (ptr p).2.down) (D.base _)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ
        (b.grow cost)) 2)).trans (D.table i)) peak (fun v => (ptr v).1)
  | external g _ => exact port g ptr peak
  | @inspect R n q m P i j p f _ _ yes no =>
    let v := (ptr f).1
    let t := decide (v.valid.1.choose = 1)
    have ht : t = true ↔ p := by
      have e := v.valid.1.choose_spec.2
      simp only [t,decide_eq_true_eq]
      rw [← Rat.cast_inj (α:=ℝ),Rat.cast_one,e];simp [flag]
    let check := Trace.test (D:=D) v t ht
    let z := if b : t = true then yes (ht.mp b) ptr peak
      else no (fun u => b (ht.mpr u)) ptr peak
    exact ⟨(check.join z.tr).pad (by omega),z.emit⟩
  | @bind R n q m c d e P Q i j t a f u v =>
    have r : fits R (D.W i) := fun p => (ptr p).2.down
    have g := a.output api r
    have jt := ((f (frame (D.W j)) (fun x => ⟨(r x).up (D.mono g.1)⟩)
      (g.2 _ Widen.id).some).output api (bounded _)).1
    let z := u ptr (jt.trans peak)
    let y := v (Bank D z.tr.out j) (fun x => z.tr.forward g.1 (ptr x))
      (z.emit _ Widen.id) Widen.id peak
    exact ⟨z.tr.join y.tr,y.emit⟩
  | reserve _ _ _ y => exact y ptr peak
  | pad _ g y => exact (y ptr peak).pad g
  | up _ g y => exact (y ptr (g.trans peak)).up g
  | @restart R n q m P Q i j t old small keep _ _ _ y =>
    let p := keep _ _ (Bank D h t) old (small _ Widen.id).some (fun u v => ⟨(ptr u).1,v⟩)
    exact y _ p Widen.id peak
  | reset _ g p z v => exact (v ptr g).reset p z

end FixedPoint.TM
