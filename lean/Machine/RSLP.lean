import RationalLP
import Machine.SimBasic

noncomputable section
namespace FixedPoint.ServiceBridge
open Finset
open Online Online.Proof Online.Check PolyOracle.LP

def costs (l : List ℚ) (m d : ℕ) (i : Fin m) := part l (2+m*d+i.val)
def matrix (l : List ℚ) (m d : ℕ) (i : Fin m) (j : Fin d) := part l (2+i.val*d+j.val)
def basicPacket (L : Solver) (l : List ℚ) (m d : ℕ) : List ℚ :=
  match L (Fin m) (Fin d) (costs l m d) (matrix l m d) univ with
  | .empty _ _ => []
  | .opt a => List.ofFn (recover L (List.finRange m) (by simp) a).w

def basic (L : Solver) (l : List ℚ) :=
  basicPacket L l ⌊part l 0⌋₊ ⌊part l 1⌋₊

variable {I : Type} [Fintype I] {d : ℕ} {l : List ℚ}
  {perm : Fin (Fintype.card I) ≃ I} {v : I → Fin d → ℝ} {cost : I → ℝ}

def down (perm : Fin (Fintype.card I) ≃ I) (μ : Law I) : PolyOracle.Law (Fin (Fintype.card I)) :=
  ⟨μ.w ∘ perm,fun _ => μ.pos _,(perm.sum_comp μ.w).trans μ.total⟩

def up (perm : Fin (Fintype.card I) ≃ I) (μ : PolyOracle.Law (Fin (Fintype.card I))) : Law I :=
  ⟨μ.w ∘ perm.symm,fun _ => μ.pos _,(perm.symm.sum_comp μ.w).trans μ.total⟩

theorem down_avg (μ : Law I) (f : I → ℝ) :
    (down perm μ).avg (f ∘ perm) = μ.avg f :=
  perm.sum_comp (fun i => μ.w i * f i)

theorem up_avg (μ : PolyOracle.Law (Fin (Fintype.card I))) (f : I → ℝ) :
    (up perm μ).avg f = μ.avg (f ∘ perm) := by
  rw [Law.avg,← perm.sum_comp]
  simp [up,PolyOracle.Law.avg]

theorem down_ok (k : Columns l perm v cost) (μ : Law I) (h : balancedLP v μ) :
    eligible (matrix l _ d) univ (down perm μ) := by
  refine ⟨fun j => ?_,fun _ _ => mem_univ _⟩
  simp only [matrix,k.matrix]
  exact (down_avg μ (fun i => v i j)).trans (h j)

theorem basic_ok (L : Solver) (k : Columns l perm v cost) (h : ∃ μ, balancedLP v μ) :
    ∃ μ, Solution (basic L l) perm v cost μ := by
  rw [basic,k.cols,k.dim,Nat.floor_natCast,Nat.floor_natCast,basicPacket]
  split
  next fail _ _ =>
    obtain ⟨μ,p⟩ := h
    exact (fail _ (down_ok k μ p)).elim
  next a _ =>
    let y := recover L (List.finRange _) (by simp) a
    let μ := up perm y.law
    refine ⟨μ,by simp,fun i => ?_,fun j => ?_,?_,fun ν e => ?_⟩
    · change (part (List.ofFn y.w) i.val:ℝ) = μ.w _
      simp [part,i.isLt,μ,up,y.read]
    · rw [show μ = up perm y.law from rfl,up_avg]
      simpa only [Function.comp_def,matrix,k.matrix] using y.zero j
    · let f := fun i : μ.Support => (⟨perm.symm i.val,i.property⟩ : y.law.Support)
      have g : Function.Injective f := fun _ _ e =>
        Subtype.ext (perm.symm.injective (congrArg Subtype.val e))
      have z := (show LinearIndependent ℝ _ from y.basic).comp f g
      simpa [PolyOracle.Law.Basic,Law.Basic,f,Function.comp_def,matrix,k.matrix] using z
    · have z := y.best _ (down_ok k ν e)
      rw [show μ = up perm y.law from rfl,up_avg,← down_avg (perm:=perm) ν]
      simpa only [Function.comp_def,PolyOracle.LP.price,costs,k.price] using z

end FixedPoint.ServiceBridge
