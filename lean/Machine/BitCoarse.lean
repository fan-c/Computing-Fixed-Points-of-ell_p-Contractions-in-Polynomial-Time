import Machine.BitFine

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite.Machine
open RatGame RatGame.View Can EAH
open Bits (Band API Code Packed frame Short Request Queries)
variable {b : Size} {D : Band b} {R U : Ports}

variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {d : State J} {w : View d} {grid : Bool}


abbrev Fine (D : Band b) (P : Data J) (grid : Bool) (O : Engine) :=
  Request D (Queries P grid) O .fine

def enter {A : API} {i j : ℕ} {O : Engine} {e : Level} {R : Ports}
    {Z : Ports → Type} {k n q l : ℕ} (hn : n ≤ b.H)
    (lift : i ≤ j) (h : Request D A O e i j R Z (n*(b.H^k+1)) q l) :
    Code b D (Request D A O e) R (b.H^(k+2)) q l Z i j := by
  have u : n*(b.H^k+1) ≤ b.H^(k+2) := by
    rw [show k+2=k+1+1 from rfl,pow_succ' b.H (k+1)]
    exact Nat.mul_le_mul hn (by have := b.pad k;have := pow_pos b.pos k;omega)
  exact Code.pad (Code.external h lift) u

variable [DecidableEq J] (O : Engine)
def fineGame (a : Frame b R s w) (k : J → Fin s.N) :
    Code b D (Fine D P grid O) R (b.H^80) (Inner.steps s.shape) (1+Inner.steps s.shape)
      (Sum.elim target boundary
        (Inner.play s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) O).val) 5 12 := by
  let v := w.v s
  let hv := inside s w
  let I := cube s k
  let hi := w.proper s k
  let ger := Inner.answer s.shape v hv I hi
  let res := O.play .fine (by intro i;norm_num [Inner.B]) ger
    le_rfl le_rfl P.fp P.fs (by intro i;norm_num [Inner.B])
  change Code b D _ _ _ _ _ (Sum.elim target boundary
    (Sum.map id (Inner.extract s.shape v hv I hi) res.val)) 5 12
  refine Code.pad (Code.table ((two (b:=b) (R:=R)).neg.save.pair two.save) (n:=b.H^79) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans (b.join 3 79)
  intro S rs ends
  have call : Code b D (Fine D P grid O) S (b.H^78) (Inner.steps s.shape) (1+Inner.steps s.shape)
      (Sum.elim target (result sample) res.val) 6 11 := by
    have h := enter (D:=D) (i:=6) (j:=11) (A:=Queries P grid) (O:=O) (R:=S) (e:=.fine) (k:=76) a.fits.inside (by decide)
      (Request.invoke (by decide : 6+1 ≤ 10) a.fits.fine a.fits.inside (by intro i;norm_num [Inner.B]) ger le_rfl le_rfl P.fp P.fs
        (by intro i;norm_num [Inner.B]) target sample
        (fun _ _ _ f p => ⟨fun j => f (p.1 j),fun j => f (p.2 j)⟩)
        (rs a.head.fee)
        (fun _ => ends) (fun _ sub => fineResponse (a.mono (rs.trans sub)) k))
    simpa only [Nat.mul_one,Nat.mul_zero,Nat.zero_add] using h
  refine Code.pad (call.bind (c:=b.H^27) (d:=0) (e:=0) ?_) (le_trans (Nat.le_succ _) (b.join 78 27))
  intro T st p
  generalize res.val = z at p ⊢
  cases z with
  | inl x => exact Code.pad (.up (.done (fun _ h k => h (p k))) (by decide : 11 ≤ 12)) (Nat.zero_le _)
  | inr r => exact Code.build (extract (a.mono (rs.trans st)) k r p)


def coarseResponse (a : Frame b R s w) (ok : Enough s) (x : Key s → ℝ)
    (hx : (w.box s).inside x) (given : ∀ i, x i ∈ₚ R) :
    Code b D (Fine D P grid O) R (b.H^84) (Inner.steps s.shape) (1+Inner.steps s.shape)
      (responseData (w.rows s) target token x (w.answer s ok O x hx).val) 3 13 := by
  let k := (w.choose s ok x hx (w.table s x) rfl).val
  let y := Inner.play s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) O
  refine Code.pad (Code.table (payTable a x given) (n:=b.H^83) ?_) (le_trans (Nat.le_succ _) (b.join 61 83))
  intro S rs z
  have j := pick (D:=D) (A:=Fine D P grid O) (a.mono rs) ok x hx z
  refine Code.pad (k:=b.H^39+b.H^82) ?_ (le_trans (Nat.le_succ _) (b.join 39 82))
  have aux (T : Ports) (st : S ⊑ₚ T) (g : Picked s k T) :
      Code b D (Fine D P grid O) T (b.H^82) (Inner.steps s.shape) (1+Inner.steps s.shape)
        (responseData (w.rows s) target token x (w.answer s ok O x hx).val) 5 13 := by
    have f := fineGame (D:=D) (grid:=grid) O (a.mono (rs.trans st)) k
    refine Code.pad (f.bind (c:=b.H^80) (d:=0) (e:=0) ?_) ?_
    case refine_2 => exact (Nat.le_succ _).trans ((b.join 80 80).trans (b.grow (by decide)))
    intro U tu e
    have h : S ⊑ₚ U := fun x => tu (st x)
    have v : Matrix s w x U := fun l i t => h (z l i t)
    have p : Picked s k U := fun i => tu (g i)
    simp only [View.answer,Paid.map,Paid.resize]
    generalize y.val = u at e ⊢
    cases u with
    | inl t => exact Code.pad (.up (.done (fun _ h k => h (e k))) (by decide : 12 ≤ 13)) (Nat.zero_le _)
    | inr t => exact Code.build (outputRow (a.mono (rs.trans h)) v p t e)
  simpa only [Nat.zero_add] using j.bind aux

abbrev Coarse (D : Band b) (P : Data J) (grid : Bool) (O : Engine) :=
  Request D (Fine D P grid O) O .coarse

def coarseGame (a : Frame b R s w) (ok : Enough s) :
    Code b D (Coarse D P grid O) R (b.H^87) (Drive.queries s) (Drive.programs s)
      (Sum.elim target (result token) (w.play s ok O).val) 1 14 := by
  classical
  have z : Block b R 72 (fun S => ∀ i, (w.box s).lo i ∈ₚ S × (w.box s).hi i ∈ₚ S) :=
    Block.all a.fits.coarse fun i =>
      (boxes a i.1 i.2).1.save.pair (boxes a i.1 i.2).2.save
  refine Code.pad (Code.table z (n:=b.H^86) ?_) (le_trans (Nat.le_succ _) (b.join 72 86))
  intro S rs corners
  exact enter (k:=84) a.fits.outside (by decide) (Request.invoke (by decide : 2+1 ≤ 13) a.fits.coarse a.fits.outside (fun i => (w.limits s i.1 i.2).2.1)
    (w.answer s ok O) (le_max_right _ _) (le_max_right _ _) P.fp P.fs
    (fun i => ⟨(w.limits s i.1 i.2).1,(w.limits s i.1 i.2).2.2⟩)
    target token (fun _ _ _ f p => ⟨fun j => f (p.1 j),
      fun j i => f (p.2.1 j i),fun l => f (p.2.2 l)⟩) (rs a.head.fee) corners
    (fun _ h => coarseResponse O (a.mono (rs.trans h)) ok))


end FixedPoint.Tariff.Finite.Machine
