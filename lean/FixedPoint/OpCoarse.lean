import FixedPoint.OpRows

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

open EAH
variable [DecidableEq J] {d : State J} {w : View d} {grid : Bool} (O : Engine)

def coarseResponse (a : Frame b R s w) (ok : Enough s) (x : Key s → ℝ)
    (hx : (w.box s).inside x) (given : ∀ i, x i ∈ₚ R) :
    Run b (Fine b P grid O) R (b.H^84) (Inner.steps s.shape) (1+Inner.steps s.shape)
      (responseData (w.rows s) target token x (w.answer s ok O x hx).val) := by
  let k := (w.choose s ok x hx (w.table s x) rfl).val
  let y := Inner.play s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) O
  refine Run.pad (Run.table (payTable a x given) (n:=b.H^83) ?_) (le_trans (Nat.le_succ _) (b.join 61 83))
  intro S rs z
  have j := pick (A:=Fine b P grid O) (a.mono rs) ok x hx z
  refine Run.pad (k:=b.H^39+b.H^82) ?_ (le_trans (Nat.le_succ _) (b.join 39 82))
  have aux (T : Ports) (st : S ⊑ₚ T) (g : Picked s k T) :
      Run b (Fine b P grid O) T (b.H^82) (Inner.steps s.shape) (1+Inner.steps s.shape)
        (responseData (w.rows s) target token x (w.answer s ok O x hx).val) := by
    have f := fineGame (grid:=grid) O (a.mono (rs.trans st)) k
    refine Run.pad (f.bind (c:=b.H^80) (d:=0) (e:=0) ?_) ?_
    case refine_2 => exact (Nat.le_succ _).trans ((b.join 80 80).trans (b.grow (by decide)))
    intro U tu e
    have h : S ⊑ₚ U := fun x => tu (st x)
    have v : Matrix s w x U := fun l i t => h (z l i t)
    have p : Picked s k U := fun i => tu (g i)
    simp only [View.answer,Paid.map,Paid.resize]
    generalize y.val = u at e ⊢
    cases u with
    | inl t => exact Run.pad (.done e) (Nat.zero_le _)
    | inr t => exact Run.build (outputRow (a.mono (rs.trans h)) v p t e)
  simpa only [Nat.zero_add] using j.bind aux

abbrev Coarse (b : Size) (P : Data J) (grid : Bool) (O : Engine) :=
  Games b (Fine b P grid O) O .coarse

def coarseGame (a : Frame b R s w) (ok : Enough s) :
    Run b (Coarse b P grid O) R (b.H^87) (Drive.queries s) (Drive.programs s)
      (Sum.elim target (result token) (w.play s ok O).val) := by
  classical
  have z : Block b R 72 (fun S => ∀ i, (w.box s).lo i ∈ₚ S × (w.box s).hi i ∈ₚ S) :=
    Block.all a.fits.coarse fun i =>
      (boxes a i.1 i.2).1.save.pair (boxes a i.1 i.2).2.save
  refine Run.pad (Run.table z (n:=b.H^86) ?_) (le_trans (Nat.le_succ _) (b.join 72 86))
  intro S rs corners
  exact invoke (k:=84) a.fits.outside (Games.invoke (fun i => (w.limits s i.1 i.2).2.1)
    (w.answer s ok O) (le_max_right _ _) (le_max_right _ _) P.fp P.fs
    (fun i => ⟨(w.limits s i.1 i.2).1,(w.limits s i.1 i.2).2.2⟩)
    target token (fun _ _ _ f p => ⟨fun j => f (p.1 j),
      fun j i => f (p.2.1 j i),fun l => f (p.2.2 l)⟩) (rs a.head.fee) corners
    (fun _ h => coarseResponse O (a.mono (rs.trans h)) ok))

end FixedPoint.Tariff.Finite
