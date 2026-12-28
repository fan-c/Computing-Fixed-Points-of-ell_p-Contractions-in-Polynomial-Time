import FixedPoint.RationalRate

noncomputable section
open Finset Real
namespace FixedPoint.RatGame

open One.Paper
structure Exact (p : Profile) : Prop where
  knots : ∀ a ∈ p.marks, a ∈ Q
  heights : ∀ a : ℝ, a ∈ Q → p.f a ∈ Q

namespace Exact
variable {J : Type} {b : State J} {j : J} {p : Profile} (g : Exact p)

theorem initial : Exact Profile.initial :=
  ⟨by simp [Profile.initial],fun _ _ => Q.one_mem⟩

include g

theorem edge (k : ℕ) : p.edge k ∈ Q := by
  unfold Profile.edge
  split
  · rename_i e
    let i : Fin p.keys.card := ⟨k,e⟩
    have t : p.node i ∈ p.keys := (p.keys.orderIsoOfFin rfl i).property
    simp only [Profile.keys,mem_insert,mem_filter] at t
    change p.node i ∈ Q
    rcases t with t|t|t
    · rw [t];exact Q.zero_mem
    · rw [t];exact Q.one_mem
    · exact g.knots _ t.1
  · exact Q.one_mem

theorem primitive {x : ℝ} (h : x ∈ Q) : p.primitive x ∈ Q := by
  apply Q.sum_mem
  intro k _
  have a := g.edge k
  have b := g.edge (k+1)
  apply Q.mul_mem (g.heights _ (by rational_data))
  simp only [Profile.clamp,min_def,max_def]
  split_ifs <;> assumption

theorem read {x : ℝ} (h : x ∈ Q) : p.read x ∈ Q := by
  rw [Profile.read_eq]
  refine Q.div_mem (Q.sub_mem (g.primitive ?_) (g.primitive ?_))
    (Q.sub_mem (g.primitive Q.one_mem) (g.primitive Q.zero_mem))
  all_goals rw [min_def];split <;> rational_data

theorem quantile (m : p.Models b j) (q : ℝ) (a : 0 ≤ q) (z : q ≤ 1) (hq : q ∈ Q) :
    (m.quantile q a z).val ∈ Q := by
  unfold Profile.Models.quantile
  split
  · exact Q.zero_mem
  split
  · exact Q.one_mem
  dsimp only [Profile.Models.pick]
  apply Q.add_mem (g.edge _)
  apply Q.mul_mem (Q.sub_mem (g.edge _) (g.edge _))
  exact Q.div_mem (Q.sub_mem hq (g.read (g.edge _)))
    (Q.sub_mem (g.read (g.edge _)) (g.read (g.edge _)))

theorem median (m : p.Models b j) : m.median.val ∈ Q := by
  dsimp only [Profile.Models.median]
  apply Q.add_mem (g.edge _)
  apply Q.mul_mem (Q.sub_mem (g.edge _) (g.edge _))
  exact Q.div_mem (Q.sub_mem (by rational_data) (g.read (g.edge _)))
    (Q.sub_mem (g.read (g.edge _)) (g.read (g.edge _)))

variable {r z : ℝ} (s : Scale r z) (m : p.Models b j)

theorem fine (i : s.Edge) : s.edge m i ∈ Q := by
  unfold Scale.edge Profile.Models.edgeAt
  exact g.quantile m _ _ _ (by rational_data)

theorem mark (a : s.ρ ∈ Q) (i : s.Mark) : s.mark m i ∈ Q := by
  have ht : s.t ∈ Q := by rw [s.dyadic];rational_data
  have hm : Scale.median m ∈ Q := g.median m
  unfold Scale.mark
  dsimp only
  split
  · rcases i with i|(_|⟨_ | _,k⟩)
    · exact g.quantile m _ _ _ (by rational_data)
    · exact hm
    · rw [Scale.raw];rational_data
    · rw [Scale.raw];rational_data
  · exact Q.zero_mem

theorem coarse (a : s.ρ ∈ Q) (i : s.Mark) :
    (s.span m i).a ∈ Q ∧ (s.span m i).b ∈ Q := by
  refine ⟨g.mark s m a i,?_⟩
  change s.next m i ∈ Q
  unfold Scale.next
  dsimp only
  split
  · exact g.mark s m a _
  · exact Q.one_mem

end Exact

end FixedPoint.RatGame
