import FixedPoint.RationalRecovery

noncomputable section
open Finset
namespace FixedPoint.RatGame
open One.Paper EAH

variable {I M H : Type} [Fintype I] {B : Box I} {U : Rows I M} {η : ℝ}
  {q l f c d m : ℕ}

def exactBox (B : Box I) := ∀ i, B.lo i ∈ Q ∧ B.hi i ∈ Q

def responseMesh (I : Type) [Fintype I] (η : ℝ) := η / (2 * Fintype.card I)

/-- Only the query sent by the real ellipsoid to its response routine is adapted.
The original box is retained, including its exact boundary. -/
def sent (B : Box I) (η : ℝ) (x : I → ℝ) (i : I) :=
  let h := responseMesh I η
  max (B.lo i) ((⌊x i / h⌋ : ℝ) * h)

theorem sent_spec [Nonempty I] (hη : 0 < η) {x : I → ℝ} (hx : B.inside x) :
    B.inside (sent B η x) ∧ near (responseMesh I η) x (sent B η x) ∧
    (η ∈ Q → exactBox B → ∀ i, sent B η x i ∈ Q) := by
  let h := responseMesh I η
  have hp : 0 < h := by unfold h responseMesh;positivity
  have a (i : I) : sent B η x i ≤ x i :=
    max_le (hx i).1 ((le_div_iff₀ hp).mp (Int.floor_le _))
  refine ⟨fun i => ⟨le_max_left _ _,(a i).trans (hx i).2⟩,fun i => ?_,?_⟩
  · have z := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x i / h))
    have l : (⌊x i / h⌋:ℝ)*h ≤ sent B η x i := le_max_right _ _
    rw [abs_of_nonneg (sub_nonneg.mpr (a i))]
    change _ ≤ h
    linarith
  · intro r b i
    have k := (b i).1
    simp only [sent,max_def,responseMesh]
    split <;> rational_data

variable (ger : Forward.Answer q l f c d m B U 0 H)

def SeenHit (η : ℝ) (a : H) :=
  ∃ x hx, (η ∈ Q → exactBox B → ∀ i, x i ∈ Q) ∧ (ger x hx).val = .inl a

def SeenRow (η : ℝ) (a : M) :=
  ∃ x hx ha, (η ∈ Q → exactBox B → ∀ i, x i ∈ Q) ∧ (ger x hx).val = .inr ⟨a,ha⟩

def tagged [Nonempty I] (hη : 0 < η) :
    Forward.Answer q l f c d m B
      (U.pull (fun a : {a // SeenRow ger η a} => a.val)) η {a // SeenHit ger η a} := by
  intro x hx
  obtain ⟨h,s,r⟩ := sent_spec hη hx
  let z := ger _ h
  refine ⟨?_,z.log,z.q_ok,z.l_ok,z.f_ok,z.c_ok,z.sized⟩
  cases hz : z.val with
  | inl a => exact .inl ⟨a,_,h,r,hz⟩
  | inr a =>
    refine .inr ⟨⟨a.val,_,h,a.property,r,hz⟩,?_⟩
    have u := lipschitz U a.val s
    have eq : 2 * Fintype.card I * responseMesh I η = η := by
      unfold responseMesh
      field_simp
    change U.u a.val x ≤ η
    linarith [a.property]

end FixedPoint.RatGame
