import Machine.FnEstimate

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {J : Type} [Fintype J] [Nonempty J] {X : Data J} {B : Band (Tariff.Finite.capacity X)}
local instance (s : String) : Decidable (Init.legalName s) := by unfold Init.legalName;infer_instance
local instance (d s : String) : Decidable (Init.other d s) := by unfold Init.other;infer_instance

open Slices
variable {u₀ : Profile} {st : FixedPoint.State J} {d : J}

variable {t : (Design.scale X).Mark} {q : ℕ}

def prices := ["2/upper","2/cap","2/penalty","2/mean"]
def work := prices ++ ["before","c"] ++ nextKeys ++ powerKeys ++ Slices.areaKeys

structure Writes (j k : ℕ) (a v : Point S) : Prop where
  same : Same a v work
  other : ∀ s ∈ prices, ∀ i l, i ≠ j ∨ l ≠ k → cell v s i l = cell a s i l

theorem Writes.thenWrite (f : Writes j k a u) (g : Writes j k u v) : Writes j k a v :=
  ⟨f.same.trans g.same,fun s e i l h => (g.other s e i l h).trans (f.other s e i l h)⟩

theorem preserve {names : List String} (f : Same a v names)
    (incl : ∀ s ∈ names, s ∈ work) (fresh : ∀ s ∈ prices, s ∉ names) : Writes j k a v :=
  ⟨f.more incl,fun s e i l _ => f.cell s (fresh s e) i l⟩

theorem saveFrame {s : String} {x : ℚ} (key : s ∈ prices) :
    Writes j k a (a.write ⟨s,j,k,0⟩ x) := by
  refine ⟨(Same.refl a).write (s:=s) ?_ _ _ _,?_⟩
  · simp only [work,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl key)))
  rintro t _ i l (ne|ne) <;> simp [afterWrite,ne]

structure AtCell (p : Env S) (X : Data J) (m : u₀.Models st d)
    (t : (Design.scale X).Mark) (j : ℕ) (v : Point S) extends Current p X u₀ j v where
  loc : num v "c" = (Design.scale X).markNumber t
  med : (cell v "1/med" j 0:ℝ) = Scale.median m
  left : (num v "startCell":ℝ) = (Design.scale X).mark m t
  right : (num v "endCell":ℝ) = (Design.scale X).next m t

variable {m₀ : u₀.Models st d}

def preserveCell := keys ++ axisNames ++ ["j","1/gap","c","1/med","startCell","endCell"]

theorem AtCell.frame {names : List String} (d : AtCell p X m₀ t j a)
    (f : Same a v names) (clean : ∀ s ∈ preserveCell, s ∉ names) : AtCell p X m₀ t j v := by
  have keep : ∀ s ∈ keys++axisNames++["j","1/gap"], s ∉ names := by
    intro s h
    apply clean
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|rfl|rfl
    · exact List.mem_append_left _ (List.mem_append.mpr h)
    · decide
    · decide
  refine ⟨d.toCurrent.carry f keep,(f.num _ (clean _ (by decide))).trans d.loc,?_,?_,?_⟩
  · rw [f.cell _ (clean _ (by decide)),d.med]
  · rw [f.num _ (clean _ (by decide)),d.left]
  · rw [f.num _ (clean _ (by decide)),d.right]

structure Saved (j k : ℕ) (s : String) (x : ℝ) (a v : Point S) : Prop where
  same : Same a v ["2/"++s]
  writes : Writes j k a v
  value : (cell v ("2/"++s) j k:ℝ) = x

theorem saveCmd {s : String} {e : E} (key : "2/"++s ∈ prices) (ja : num a "j" = j)
    (idx : num a "c" = k) (value : (val a.mem e:ℝ) = x) (ok : bitsOK p.W (val a.mem e)) :
    ∃ v, Runs p (put₂ s (r "j") (r "c") e) a v ∧ Saved j k s x a v := by
  have r₁ : ⌊val a.mem (r "j")⌋₊ = j := by rw [reg,ja,Nat.floor_natCast]
  have r₂ : ⌊val a.mem (r "c")⌋₊ = k := by rw [reg,idx,Nat.floor_natCast]
  refine ⟨a.write ⟨"2/"++s,j,k,0⟩ (val a.mem e),Runs.put r₁ r₂ rfl rfl ok,(Same.refl a).write (by simp) _ _ _,saveFrame key,?_⟩
  rw [afterWrite,if_pos (by simp)];exact value

theorem AtCell.put {s : String} {e : E} {l : ℕ} (d : AtCell p X m₀ t j a)
    (h : Budget p X B) (key : "2/"++s ∈ prices) (value : (val a.mem e:ℝ) = x)
    (small : Short (B.W l) x) (level : l ≤ 32) :
    ∃ v, Runs p (put₂ s (r "j") (r "c") e) a v ∧
      Saved j ((Design.scale X).markNumber t) s x a v :=
  saveCmd key d.index d.loc value (store (h.cap level) small value)

end FixedPoint.Online.Proof.Rational
