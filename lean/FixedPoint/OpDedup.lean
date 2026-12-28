import FixedPoint.OpRun

noncomputable section
open Finset
namespace FixedPoint.Tariff

/-- Filter and compare the unsorted list of candidates *before* passing
to a finite set. Coincident candidates are all charged. Once these flags
are available the first occurrence of each retained key is determined. -/
def Classified {I : Type} (f : I → ℝ) (S : Ports) :=
  ∀ i, f i ∈ₚ S × flag (0 ≤ f i ∧ f i ≤ 1) ∈ₚ S × flag (f i = 0) ∈ₚ S ×
    flag (f i = 1) ∈ₚ S × ∀ j, flag (f i = f j) ∈ₚ S

open Can
variable {b : Size} {R : Ports} {I : Type} [Fintype I]

def classify {k : ℕ} (h : Fintype.card I ≤ b.H) (f : I → ℝ)
    (v : ∀ i, Can b R k (f i)) : Block b R (k+10) (Classified f) := by
  have data (i) := (v i).save.pair ((((zero.le (v i)).conj ((v i).le one)).save).pair
    (((v i).eq zero).save.pair (((v i).eq one).save.pair
      (Block.all h fun j => ((v i).eq (v j)).save))))
  exact (Block.all h data).up (by omega)

/-- A key is represented by the first raw index in its equality class.
The comparisons between all raw pairs are stored by classify. -/
def representative (f : I → ℝ) (x : ℝ) (h : x ∈ univ.image f) : {i // f i = x} :=
  Scan.first (fun i => f i = x) (by
    obtain ⟨i,_,e⟩ := mem_image.mp h
    exact ⟨i,e⟩)

def classifiedImage {k : ℕ} (h : Fintype.card I ≤ b.H) (f : I → ℝ)
    (v : ∀ i, Can b R k (f i)) (p : Profile)
    (eq : p.marks = univ.image f) :
    Block b R (k+10) (fun S => Classified f S × ∀ x ∈ p.marks, x ∈ₚ S) := by
  refine (classify h f v).weaken fun _ _ a => ⟨a,?_⟩
  intro x hx
  rw [eq] at hx
  let i := representative f x hx
  exact i.property ▸ (a i.val).1

end FixedPoint.Tariff
