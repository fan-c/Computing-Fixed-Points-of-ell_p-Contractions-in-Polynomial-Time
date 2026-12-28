import Machine.FnFineWork

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

open Games Dialog
variable {ms : List (boxGame p P level z).M}
  {q : View.Key (scale (rounded P p.x.snap)) → ℝ}
  {χ : Interior (scale (rounded P p.x.snap)) → Bool}

variable {k₁ : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N} {d : Fin p.x.d}
  {x₁ : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ}

open Check
variable {ts : List (innerBox p P level z k₁).M}

open Finset

theorem paidRows {G : Dialog.Game} {l : List ℚ} {f : G.Cert} {ws : List G.M}
    (g : Final G ws l f) (r : G.M → ℝ) :
    f.μ.avg (fun i => r (f.ms i)) =
      ∑ i : Fin ws.length, (part l (1+i.val):ℝ) * r (ws.get i) := by
  classical
  let E : Fin ws.length → Fin G.N := fun i => i.castLE g.num
  let z := fun i => f.μ.w i * r (f.ms i)
  have eq : ∑ i ∈ univ.image E, z i = ∑ i, z i := by
    apply sum_subset (subset_univ _)
    intro i _ out
    have le : ws.length ≤ i.val := by
      by_contra! lt
      exact out (mem_image.mpr ⟨⟨i.val,lt⟩,mem_univ _,Fin.ext rfl⟩)
    unfold z;rw [g.pad i le,zero_mul]
  change ∑ i, z i = _
  have inj : Function.Injective E := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=G.N)) e)
  rw [← eq,sum_image inj.injOn]
  apply sum_congr rfl
  intro i _
  unfold z E;rw [g.enc,g.ids]

theorem adjDistinct (i : Fin n) : i.castSucc ≠ i.succ := by
  intro e
  have h := congrArg Fin.val e
  change i.val = i.val+1 at h
  omega

end FixedPoint.Online.Proof.Rational
