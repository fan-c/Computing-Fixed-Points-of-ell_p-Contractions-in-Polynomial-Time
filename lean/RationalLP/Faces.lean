import RationalLP.Vertex

noncomputable section
namespace PolyOracle.LP
open Finset


def eval {I J : Type} [Fintype J] (c : I → ℚ) (V : I → J → ℚ) (x : J → ℝ) (i : I) :=
  (c i:ℝ) + ∑ j, (V i j:ℝ) * x j

variable {I J : Type} [Fintype I] [Fintype J] {c : I → ℚ} {V : I → J → ℚ} {s : Finset I}

def price (c : I → ℚ) (μ : Law I) := μ.avg (fun i => (c i:ℝ))
def eligible (V : I → J → ℚ) (s : Finset I) (μ : Law I) :=
  (∀ j, μ.avg (fun i => (V i j:ℝ)) = 0) ∧ ∀ i, 0 < μ.w i → i ∈ s

/-- Ordinary equality LP on a face of the simplex. The dual point
is proof data only. No dual coordinates are read. -/
structure Minimum (c : I → ℚ) (V : I → J → ℚ) (s : Finset I) where
  value : ℚ
  w : I → ℚ
  law : Law I
  read : ∀ i, (w i:ℝ) = law.w i
  ok : eligible V s law
  atVal : price c law = value
  best : ∀ μ, eligible V s μ → (value:ℝ) ≤ price c μ
  dual : ∃ x, ∀ i ∈ s, (value:ℝ) ≤ eval c V x i

inductive Outcome (c : I → ℚ) (V : I → J → ℚ) (s : Finset I)
  | empty (fail : ∀ μ, ¬ eligible V s μ)
      (separate : ∃ x, ∀ i ∈ s, 0 ≤ eval c V x i)
  | opt (a : Minimum c V s)

abbrev Solver := ∀ (I J : Type) [Fintype I] [Fintype J]
  (c : I → ℚ) (V : I → J → ℚ) (s : Finset I), Outcome c V s

def meets (c : I → ℚ) (V : I → J → ℚ) (b : ℚ) (s : Finset I) :=
  ∃ μ, eligible V s μ ∧ price c μ ≤ (b:ℝ)

def test (L : Solver) (c : I → ℚ) (V : I → J → ℚ) (b : ℚ) (s : Finset I) : Bool :=
  match L I J c V s with
  | .empty _ _ => false
  | .opt a => decide (a.value ≤ b)

theorem test_spec (L : Solver) (b : ℚ) :
    test L c V b s = true ↔ meets c V b s := by
  unfold test
  cases L I J c V s with
  | empty h _ =>
    exact ⟨fun e => by contradiction,fun ⟨μ,g,_⟩ => (h μ g).elim⟩
  | opt a =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨a.law,a.ok,a.atVal.trans_le (by exact_mod_cast h)⟩
    · rintro ⟨μ,g,h⟩
      exact_mod_cast (a.best μ g).trans h

omit [Fintype J] in
theorem meets.up {b : ℚ} {t : Finset I} (h : meets c V b s) (sub : s ⊆ t) :
    meets c V b t := by
  obtain ⟨μ,⟨z,p⟩,k⟩ := h
  exact ⟨μ,⟨z,fun i hi => sub (p i hi)⟩,k⟩

variable [DecidableEq I]

/-- Retain only the scalar projection of each face test. The counter
increments once for each tested slot, including any redundant test. -/
def sweep (L : Solver) (c : I → ℚ) (V : I → J → ℚ) (b : ℚ) :
    List I → Finset I → Finset I × ℕ
  | [], t => (t,0)
  | i::is, t =>
    let r := sweep L c V b is (if test L c V b (t.erase i) then t.erase i else t)
    (r.1, r.2+1)

theorem swept (L : Solver) {b : ℚ} (is : List I) (p : meets c V b s) :
    let r := sweep L c V b is s
    r.2 = is.length ∧ r.1 ⊆ s ∧ meets c V b r.1 ∧
      ∀ i ∈ is, i ∈ r.1 → ¬ meets c V b (r.1.erase i) := by
  induction is generalizing s with
  | nil => exact ⟨rfl,Subset.rfl,p,by simp⟩
  | cons i is ih =>
    simp only [sweep,List.length_cons]
    split
    next h =>
      obtain ⟨n,u,v,d⟩ := ih ((test_spec L _).mp h)
      refine ⟨congrArg Nat.succ n,u.trans (erase_subset _ _),v,?_⟩
      intro j hj k
      rcases List.mem_cons.mp hj with rfl|a
      · exact ((mem_erase.mp (u k)).1 rfl).elim
      · exact d j a k
    next h =>
      obtain ⟨n,u,v,d⟩ := ih p
      refine ⟨congrArg Nat.succ n,u,v,?_⟩
      intro j hj k
      rcases List.mem_cons.mp hj with rfl|a
      · intro e
        exact h ((test_spec L _).mpr (e.up (erase_subset_erase _ u)))
      · exact d j a k

omit [Fintype J] in
theorem minimal_basic {μ : Law I} {b : ℚ} {is : List I}
    (h : eligible V s μ) (v : price c μ ≤ b) (all : ∀ i, i ∈ is)
    (d : ∀ i ∈ is, i ∈ s → ¬ meets c V b (s.erase i)) :
    μ.Basic (fun i j => (V i j : ℝ)) := by
  by_contra e
  obtain ⟨ν,g,t,k⟩ := μ.eliminate _ (fun i => (c i:ℝ)) e
  obtain ⟨i,hi,absent⟩ := not_subset.mp g.2
  refine d i (all i) (h.2 i (mem_filter.mp hi).2)
    ⟨ν,⟨fun j => (t j).trans (h.1 j),?_⟩,k.trans v⟩
  intro j hj
  have x : j ∈ ν.supp := mem_filter.mpr ⟨mem_univ _,hj⟩
  exact mem_erase.mpr ⟨fun eq => absent (eq ▸ x),h.2 j (mem_filter.mp (g.1 x)).2⟩

end PolyOracle.LP
