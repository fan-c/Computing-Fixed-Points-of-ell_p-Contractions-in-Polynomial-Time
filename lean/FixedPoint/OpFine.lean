import FixedPoint.OpGames

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

open EAH
variable {d : State J} {w : View d} {grid : Bool}

omit [Nonempty J] in
def test (a : Frame b R s w) {x : J → ℝ} (v : ∀ j, x j ∈ₚ R)
    (y : ∀ j, P.O x j ∈ₚ R) :
    Can b R 69 (flag (P.test x)) := by
  have score {z : ℝ} (u : Can b R 52 z) : Can b R 66 (P.score z) := by
    unfold Data.score Data.power
    rw [← a.head.order]
    exact u.mul (a.power u)
  have cost : Can b R 68 (∑ j, P.score |P.residual x j|) :=
    total a.fits.dim fun j => score (((((one.sub (read a.head.discount)).mul
      (read (y j))).sub (read (v j))).abs).up (by decide))
  exact cost.le ((a.integral.test one
    ((numeral 3 (by decide)).div (numeral 4 (by decide)))).mul
      (score (((read a.head.acc).div two).up (by decide))))

def tangent {l h x g : ℝ} (a : Can b R 16 l) (z : Can b R 16 h)
    (u : x ∈ₚ R) (v : Can b R 3 g) :
    Can b R 20 (FixedPoint.tangent l h x g) :=
  v.sub ((((read u).eq a).test (v.minimum zero) zero).add
    (((read u).eq z).test (v.maximum zero) zero))

abbrev inside (s : Scale (P.p-1) P.z) (w : View d) := fun j => s.inside (w.valid j)

def sample {E : Type} {u : Draft.Shape (P.p-1) P.z}
    {v : J → E → ℝ} {hv : ∀ j e, v j e ∈ Set.Icc (0:ℝ) 1} {I : Cell J E} {hi : I.Proper v}
    (z : Inner.Sample u v hv I hi) (R : Ports) :=
  (∀ j, z.x j ∈ₚ R) × ∀ j, z.g j ∈ₚ R

def fineResponse (a : Frame b R s w) (k : J → Fin s.N)
    (q : Inner.Key s.shape → ℝ) (hq : (Inner.B s.shape).inside q) (given : ∀ i, q i ∈ₚ R) :
    Run b (Query P grid) R (b.H^76) 1 0
      (responseData (Inner.rows s.shape (w.v s) (inside s w) (cube s k) (w.proper s k))
        target sample q
        (Inner.answer s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) q hq).val) := by
  let C := cell (w.v s) (inside s w) (cube s k) (w.proper s k)
  let u := fun j => (s.shape.respondI (C j) (fun i => q (j,i))).val
  let x := Inner.point s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) u
  have hx := Inner.cube s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) u
  have loc (j) : Local b R s (C j) :=
    ⟨a.fits,a.head,(a.point j _).up (by decide),(a.point j _).up (by decide)⟩
  have point (j) : Can b R 51 (x j) :=
    (loc j).answer _ (fun i => given (j,i)) _ (loc j).physical
  have copy (j) : Can b R 61 (send P grid x j) := by
    unfold send;split
    · exact (point j).snap (hx j) (Nat.le_of_succ_le a.fits.bits) (read a.head.bits)
    · exact (point j).up (by decide)
  let t := fun i : Inner.Key s.shape => s.shape.φI (C i.1) (u i.1) i.2
  have tab : Block b R 66 (fun T =>
      ((∀ j, x j ∈ₚ T) × ∀ j, send P grid x j ∈ₚ T) × ∀ i, t i ∈ₚ T) :=
    ((Block.all a.fits.dim fun j => (point j).save).pair
      (Block.all a.fits.dim fun j => (copy j).save)).pair
        (Block.all a.fits.fine fun i => ((loc i.1).answer _ (fun l => given (i.1,l))
          _ ((loc i.1).feature i.2)).save)
  refine Run.pad (Run.table tab (n:=b.H^74) ?_) ?_
  case refine_2 => exact (Nat.le_succ _).trans ((b.join 66 74).trans (b.grow (by decide)))
  rintro S rs ⟨⟨xx,yy⟩,tt⟩
  refine Run.pad (Run.call (Query.point x hx xx yy) (q:=0) (m:=0) (n:=b.H^72) ?_) ?_
  case refine_2 =>
    have e : 1+Fintype.card J ≤ b.H^1 := by
      rw [pow_one];have := a.fits.dim;have := a.fits.d;have := b.ample;omega
    exact (Nat.add_le_add_right e _).trans
      ((Nat.le_succ _).trans ((b.join 1 72).trans (b.grow (by decide))))
  intro T st out
  have u' := a.mono (rs.trans st)
  have v := fun j => st (xx j)
  have g (j) : Can b T 3 (P.residual x j) :=
    ((one.sub (read u'.head.discount)).mul (read (out j))).sub (read (v j))
  let row := Inner.gradient s.shape (w.v s) (inside s w) (cube s k) (w.proper s k) u x (P.residual x)
  have rows (i) : Can b T 21 (row i) :=
    (tangent (u'.point i.1 _) (u'.point i.1 _) (v i.1) (g i.1)).mul (read (st (tt i)))
  have done := ((test u' v out).save).pair
    (((Block.all a.fits.dim fun j => (g j).save).pair (Block.all a.fits.fine fun i =>
      (rows i).save)).pair (zero (b:=b) (R:=T)).save)
  refine Run.pad ((Run.build done).bind (c:=0+1) (d:=0) (e:=0) ?_) ?_
  case refine_2 =>
    change b.H^71+1 ≤ b.H^72
    have d : 64*b.H^71 ≤ b.H^72 := b.pad 71
    have h := pow_pos b.pos 71
    omega
  rintro W tw ⟨decision,⟨gg,rr⟩,z⟩
  have hit : ∀ j, x j ∈ₚ W := fun j => tw (v j)
  refine Run.inspect decision ?_ ?_
  · intro yes
    apply Run.done
    simp only [Inner.answer,query,Paid.map]
    split <;> split
    all_goals first | exact hit | contradiction | exact ⟨⟨hit,gg⟩,z,rr⟩
  · intro no
    apply Run.done
    simp only [Inner.answer,query,Paid.map]
    split <;> split
    all_goals first | exact ⟨⟨hit,gg⟩,z,rr⟩ | contradiction | exact hit

end FixedPoint.Tariff.Finite
