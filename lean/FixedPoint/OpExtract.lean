import FixedPoint.OpFine

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

open EAH
variable {d : State J} {w : View d} {grid : Bool}
def boundary {E : Type} [Fintype E] {v : J → E → ℝ} {I : Cell J E}
    (z : Boundary P v I) (R : Ports) := ∀ j e, z.c j e ∈ₚ R

def extract (a : Frame b R s w) (k : J → Fin s.N)
    (z : Certificate (Inner.B s.shape) (Inner.rows s.shape (w.v s) (inside s w)
      (cube s k) (w.proper s k)) P.fee (Inner.steps s.shape)) (p : result sample z R) :
    Block b R 27 (boundary (Inner.extract s.shape (w.v s) (inside s w)
      (cube s k) (w.proper s k) z)) := by
  let xs := fun i => (z.ms i).x
  let gs := fun i => (z.ms i).g
  let I := cube s k
  have m : Fintype.card (Fin (Inner.steps s.shape)) ≤ b.H := by simpa using a.fits.inside
  have g (i j e) : Can b R 19 (I.edge (w.v s) (xs i) (gs i) j e) := by
    have u := read (b:=b) ((p.2 i).1.1 j)
    have v := read (b:=b) ((p.2 i).1.2 j)
    have l := (u.eq (a.point j (I.lo j))).test (v.minimum zero) zero
    have r := (u.eq (a.point j (I.hi j))).test (v.maximum zero) zero
    unfold Cell.edge weightOne
    apply Can.add (k:=18) (l:=18)
    · split
      · exact l
      · exact zero.up (by decide)
    · split
      · exact r
      · exact zero.up (by decide)
  change Block b R 27 (fun S => ∀ j e, (Scalar.certificate I (w.v s) z.μ xs gs).val j e ∈ₚ S)
  rw [Scalar.certificate_eq]
  exact Block.all a.fits.dim fun j => Block.all a.fits.edge fun e =>
    (avg (μ:=z.μ) m (fun i => read (p.1 i)) (fun i => g i j e)).save

abbrev Fine (b : Size) (P : Data J) (grid : Bool) (O : Engine) :=
  Games b (Query P grid) O .fine

variable [DecidableEq J] (O : Engine)
def fineGame (a : Frame b R s w) (k : J → Fin s.N) :
    Run b (Fine b P grid O) R (b.H^80) (Inner.steps s.shape) (1+Inner.steps s.shape)
      (Sum.elim target boundary
        (Inner.play s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) O).val) := by
  let v := w.v s
  let hv := inside s w
  let I := cube s k
  let hi := w.proper s k
  let ger := Inner.answer s.shape v hv I hi
  let res := O.play .fine (by intro i;norm_num [Inner.B]) ger
    le_rfl le_rfl P.fp P.fs (by intro i;norm_num [Inner.B])
  change Run b _ _ _ _ _ (Sum.elim target boundary
    (Sum.map id (Inner.extract s.shape v hv I hi) res.val))
  refine Run.pad (Run.table ((two (b:=b) (R:=R)).neg.save.pair two.save) (n:=b.H^79) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans (b.join 3 79)
  intro S rs ends
  have call : Run b (Fine b P grid O) S (b.H^78) (Inner.steps s.shape) (1+Inner.steps s.shape)
      (Sum.elim target (result sample) res.val) := by
    have h := invoke (b:=b) (A:=Query P grid) (O:=O) (R:=S) (e:=.fine) (k:=76) a.fits.inside
      (Games.invoke (by intro i;norm_num [Inner.B]) ger le_rfl le_rfl P.fp P.fs
        (by intro i;norm_num [Inner.B]) target sample
        (fun _ _ _ f p => ⟨fun j => f (p.1 j),fun j => f (p.2 j)⟩)
        (rs a.head.fee)
        (fun _ => ends) (fun _ sub => fineResponse (a.mono (rs.trans sub)) k))
    simpa only [Nat.mul_one,Nat.mul_zero,Nat.zero_add] using h
  refine Run.pad (call.bind (c:=b.H^27) (d:=0) (e:=0) ?_) (le_trans (Nat.le_succ _) (b.join 78 27))
  intro T st p
  generalize res.val = z at p ⊢
  cases z with
  | inl x => exact Run.pad (.done p) (Nat.zero_le _)
  | inr r => exact Run.build (extract (a.mono (rs.trans st)) k r p)

end FixedPoint.Tariff.Finite
