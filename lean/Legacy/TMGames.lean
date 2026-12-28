import Legacy.TMServices

/-! Retained EAH callbacks are replayed from the center and mass alone.
No controller register table is imported from the game service. -/
noncomputable section
namespace FixedPoint.TM
open Bits Tariff RatGame EAH Tariff.Finite
variable {b : Size} {D : Band b} {O : Engine} {A : API} {e : Level}

def gameTag : Level → Bool → Fin 8
  | .coarse, false => 3
  | .coarse, true => 4
  | .fine, false => 5
  | .fine, true => 6

def gamePort (backend : Distribution D O) (base : Meets D A) (sub : Adapter D A) :
    Adapter D (Request D A O e) := by
  intro i j R p n q l cmd h ptr peak
  cases cmd with
  | @invoke I M H _ _ _ R B U η q l f c d m k i j levels dim budget valid ger hd hm hη hi box
        finish keep move tol corners body =>
    have r : fits R (D.W i) := fun p => (ptr p).2.down
    have rows (x) (hx) (sx : ∀ k, Short (D.W (i+1)) (x k)) :
        Packed D j (responseData U finish keep x (ger x hx).val) :=
      ((body (frame (D.W (i+1))) (fun p => ⟨(r p).up (D.mono (Nat.le_succ _))⟩) x hx
        (fun k => ⟨sx k⟩)).output base (bounded _)).2
    have delivered := backend.deliver e valid ger hd hm hη hi box i j levels dim budget (r tol)
      (fun u => ⟨r (corners u).1,r (corners u).2⟩) (by
        intro x hx sx z hz
        have a := rows x hx sx
        rw [hz] at a
        obtain ⟨a⟩ := a _ Widen.id
        exact ⟨a.2.1.down,fun u => (a.2.2 u).down⟩)
    let replay (tag : Fin 8) (t : H ⊕ M) (origin : Origin (D.W (i+1)) ger t)
        (mass : ℝ) (small : Short (D.W (j+1)) mass)
        (s : Tape) (map : Ref (D.W 32) h ⊑ₚ Ref (D.W 32) s) :
        Build D s (b.H^k+1) (j+1)
          (fun T => mass ∈ₚ T × Sum.elim finish (record U keep) t T) := by
      let x := origin.choose
      have hx := origin.choose_spec.choose
      have sx : ∀ k, Short (D.W (i+1)) (x k) := origin.choose_spec.choose_spec.1
      have eq : Sum.map id Subtype.val (ger x hx).val = t := origin.choose_spec.choose_spec.2
      let args := ((Args.single (map (ptr tol).1)).add
        (Args.all (f:=B.lo) (fun l => map (ptr (corners l).1).1))).add
        (Args.all (f:=B.hi) (fun l => map (ptr (corners l).2).1))
      let v := (Vector.of (f:=x) (fun l => (sx l).up (D.mono (show i+1 ≤ 32 by omega)))).pair
        (Vector.singleton (small.up (D.mono peak)))
      let a := exchange (D:=D) (p:=1) tag args v (by omega) (by omega)
      let old : R ⊑ₚ Bank D a.out (i+1) := fun u =>
        ⟨a.lift (map (ptr u).1),⟨(r u).up (D.mono (Nat.le_succ _))⟩⟩
      let center (l) : x l ∈ₚ Bank D a.out (i+1) :=
        ⟨Ref.shift s (v.atKey (.inl l)),⟨sx l⟩⟩
      let z := compile (body _ old x hx center) base sub (h:=a.out) Widen.id (by omega)
      let all := (a.join z.tr).pad (m:=b.H^k+1) (by omega)
      refine ⟨all,fun T y => ⟨y ⟨z.tr.lift (Ref.shift s (v.atKey (.inr ()))),⟨small⟩⟩,?_⟩⟩
      have out := z.emit T (fun p => y (widen (Nat.le_succ _) p))
      rw [← eq]
      unfold responseData at out
      generalize (ger x hx).val = ans at out ⊢
      cases ans <;> exact out
    generalize (O.play e valid ger hd hm hη hi box).val = ans at delivered ⊢
    cases ans with
    | inl target =>
      have zero : Short (D.W (j+1)) 0 := Bits.zero.up (Nat.zero_le _)
      let p := replay (gameTag e true) (.inl target) delivered 0 zero h Widen.id
      exact ⟨p.tr.pad (Nat.le_mul_of_pos_left _ (by unfold calls cutBudget;omega)),
        fun T y => (p.emit T y).2⟩
    | inr z =>
      change ∀ k, _ ∧ _ at delivered
      let a := Build.many (D:=D) (h:=h) (j:=j+1) (n:=b.H^k+1)
        (F:=fun l T => z.μ.w l ∈ₚ T × record U keep (z.ms l) T)
        (fun l s y => replay (gameTag e false) (.inr (z.ms l)) (delivered l).2
          (z.μ.w l) (delivered l).1 s y)
      exact ⟨a.tr.pad (by simp),fun T y =>
        ⟨fun l => (a.emit T y l).1,fun l => (a.emit T y l).2⟩⟩

end FixedPoint.TM
