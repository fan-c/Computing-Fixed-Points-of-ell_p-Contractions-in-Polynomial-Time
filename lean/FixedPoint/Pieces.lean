import FixedPoint.DraftArithmetic
import FixedPoint.Correspondence

/-! Actual geometric pieces of one manuscript cell. The coordinate tag
consists of a side and a scale. Scale zero is the short end piece. -/
noncomputable section
open Finset Real
namespace FixedPoint.Draft

structure Span where
  a : ℝ
  b : ℝ
  lo : 0 ≤ a
  lt : a < b
  hi : b ≤ 1

def Span.mem (C : Span) (x : ℝ) := C.a ≤ x ∧ x ≤ C.b

theorem Span.unit {C : Span} {x : ℝ} (hx : C.mem x) : x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨C.lo.trans hx.1,hx.2.trans C.hi⟩

structure Shape (r ζ : ℝ) where
  k : ℕ
  n : ℕ
  bits : ℕ
  h : ℝ
  hr : 0 < r
  hz : 0 < ζ
  step : (r+1)*h^min 1 r ≤ ζ/4
  tail : (1/2:ℝ)^n ≤ ζ/4
  cap : 1 ≤ h*(1+1/(4*(r+1)))^k
  grid : 1 ≤ h*(2:ℝ)^bits

namespace Shape
variable {r ζ : ℝ} (s : Shape r ζ) (C : Span)
abbrev Tag := Bool × Fin (s.k+1)
abbrev Key := s.Tag × Option (Fin s.n)

def μ (C : Span) := (C.b-C.a)/2
def rad (C : Span) (r : ℝ) (i : ℕ) := μ C/(1+1/(4*(r+1)))^i

theorem radii (hr : 0 < r) (i : ℕ) :
    0 < rad C r i ∧ rad C r i ≤ μ C ∧
      rad C r i = rad C r (i+1) + rad C r (i+1)/(4*(r+1)) := by
  have hp : 0 < μ C := half_pos (sub_pos.mpr C.lt)
  have hq : 0 < 4*(r+1) := by positivity
  have t : 0 < 1+1/(4*(r+1)) := by positivity
  unfold rad
  refine ⟨by positivity, div_le_self hp.le (one_le_pow₀ (by linarith [one_div_pos.mpr hq])),?_⟩
  rw [pow_succ]
  field_simp

def inn (i : Fin (s.k+1)) := if i.val = 0 then 0 else rad C r i.val
def out (i : Fin (s.k+1)) := if i.val = 0 then rad C r s.k else rad C r (i.val-1)

theorem ends (i : Fin (s.k+1)) :
    0 ≤ s.inn C i ∧ s.inn C i < s.out C i ∧ s.out C i ≤ μ C ∧
    (if i.val = 0 then s.out C i-s.inn C i ≤ s.h else 4*(r+1)*(s.out C i-s.inn C i) ≤ s.inn C i) := by
  unfold inn out
  split
  · have hm : μ C ≤ 1 := by unfold μ;linarith [C.lo,C.hi]
    have hr := s.hr
    exact ⟨le_rfl,(radii C s.hr _).1,(radii C s.hr _).2.1,
      (by rw [sub_zero,rad];exact (div_le_iff₀ (by positivity)).mpr (hm.trans s.cap))⟩
  · next h =>
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hj,Nat.succ_sub_one]
    have e := (radii C s.hr j).2.2
    have ht := (radii C s.hr (j+1)).1
    have hr := s.hr
    refine ⟨ht.le,by linarith [show 0 < rad C r (j+1)/(4*(r+1)) by positivity],
      (radii C s.hr j).2.1,?_⟩
    rw [e,add_sub_cancel_left,mul_div_cancel₀ _ (by positivity)]

def a (i : s.Tag) := if i.1 then C.b - s.out C i.2 else C.a + s.inn C i.2
def b (i : s.Tag) := if i.1 then C.b - s.inn C i.2 else C.a + s.out C i.2

theorem geometry (i : s.Tag) :
    C.a ≤ s.a C i ∧ s.a C i < s.b C i ∧ s.b C i ≤ C.b ∧
    (if i.2.val = 0 then s.b C i-s.a C i ≤ s.h else
       (4*(r+1)*(s.b C i-s.a C i) ≤ s.a C i-C.a ∧
        4*(r+1)*(s.b C i-s.a C i) ≤ C.b-s.b C i)) := by
  obtain ⟨p,l,t,u⟩ := s.ends C i.2
  unfold μ at t
  have d : s.b C i-s.a C i = s.out C i.2-s.inn C i.2 := by
    unfold b a;split <;> ring
  rw [d]
  unfold a b
  split <;> refine ⟨by linarith,by linarith,by linarith,?_⟩ <;>
    (by_cases hz : i.2.val = 0 <;> simp only [hz,if_true,if_false] at u ⊢ <;>
      first | exact u | exact ⟨by linarith,by linarith⟩)

theorem layers_cover (x : ℝ) (q : x ≤ μ C) (k : ℕ) :
    x ≤ rad C r k ∨ ∃ i ≤ k, i ≠ 0 ∧ rad C r i ≤ x ∧ x ≤ rad C r (i-1) := by
  induction k with
  | zero => exact Or.inl (by simpa [rad] using q)
  | succ k ih =>
    rcases ih with h|⟨i,hi,hz,h⟩
    · rcases le_total x (rad C r (k+1)) with l|l
      · exact Or.inl l
      · exact Or.inr ⟨k+1,le_rfl,Nat.succ_ne_zero _,l,h⟩
    · exact Or.inr ⟨i,by omega,hz,h⟩

theorem radial_cover (x : ℝ) (p : 0 ≤ x) (q : x ≤ μ C) :
    ∃ i, s.inn C i ≤ x ∧ x ≤ s.out C i := by
  rcases layers_cover (r := r) C x q s.k with h|⟨i,hi,hz,h⟩
  · exact ⟨⟨0,Nat.zero_lt_succ _⟩,by simpa [inn,out] using And.intro p h⟩
  · exact ⟨⟨i,by omega⟩,by simpa [inn,out,hz] using h⟩

/-- Left half at consecutive addresses 0 to k. Its successive radii
are 0, rad k, ..., rad 0. The right half is its reflection. -/
def halfAddress (i : Fin (s.k+1)) := if i.val = 0 then 0 else s.k+1-i.val

def address (i : s.Tag) : Fin (2*(s.k+1)) :=
  let j := s.halfAddress i.2
  ⟨if i.1 then 2*(s.k+1)-1-j else j,by
    unfold j halfAddress
    split_ifs <;> omega⟩

theorem address_injective : Function.Injective s.address := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have eq := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  clear h
  cases b <;> cases c <;> simp only [address,halfAddress,Bool.false_eq_true,if_false,if_true] at eq <;>
    split_ifs at eq <;> first | exact Prod.ext rfl (Fin.ext (by change i.val = j.val; omega)) | omega

def physical : s.Tag ≃ Fin (2*(s.k+1)) :=
  Equiv.ofBijective s.address ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨s.address_injective,by simp [Tag]⟩)

def bands := List.ofFn s.physical.symm

theorem bands_mem (i : s.Tag) : i ∈ s.bands :=
  List.mem_ofFn.mpr ⟨_,s.physical.symm_apply_apply i⟩

theorem bands_count : s.bands.length = Fintype.card s.Tag := by
  simp [bands,Tag]
  omega

theorem bands_index {i : ℕ} (h : i < s.bands.length) :
    (s.address s.bands[i]).val = i := by
  change (s.physical (List.ofFn s.physical.symm)[i]).val = _
  rw [List.getElem_ofFn,Equiv.apply_symm_apply]

def locate (x : ℝ) (hx : C.mem x) : {i : s.Tag // s.a C i ≤ x ∧ x ≤ s.b C i} :=
  Scan.firstOn _ s.bands (by
    obtain ⟨l,u⟩ := hx
    rcases le_total (x-C.a) (μ C) with h|h
    · obtain ⟨i,p,q⟩ := s.radial_cover C _ (by linarith) h
      exact ⟨(false,i),s.bands_mem _,by simp only [a,b,Bool.false_eq_true,if_false];constructor <;> linarith⟩
    · have y : C.b-x ≤ μ C := by unfold μ at *;linarith
      obtain ⟨i,p,q⟩ := s.radial_cover C _ (by linarith) y
      exact ⟨(true,i),s.bands_mem _,by simp only [a,b,if_true];constructor <;> linarith⟩)

def width (i : s.Tag) := s.b C i - s.a C i
def ratio (i : s.Tag) (v : ℝ) :=
  if i.2.val = 0 then 0 else -s.width C i / (v-s.a C i)

theorem off {v : ℝ} (hv : ¬C.mem v) (i : s.Tag) :
    0 < |v-s.a C i| ∧ (r+1)*|s.ratio C i v| ≤ 1/4 := by
  obtain ⟨l,h,u,e⟩ := s.geometry C i
  have hr := s.hr
  have side : v < C.a ∨ C.b < v := by unfold Span.mem at hv;push Not at hv; exact or_iff_not_imp_left.mpr fun h => hv (le_of_not_gt h)
  have hp : 0 < |v-s.a C i| := abs_pos.mpr (by rcases side with t|t <;> linarith)
  refine ⟨hp,?_⟩
  unfold ratio width
  split
  · norm_num
  · next f =>
    rw [if_neg f] at e
    obtain ⟨a,b⟩ := e
    rw [abs_div,abs_neg,abs_of_pos (sub_pos.mpr h),← mul_div_assoc,div_le_iff₀ hp]
    rcases side with t|t
    · linarith [neg_le_abs (v-s.a C i)]
    · linarith [le_abs_self (v-s.a C i)]

end Shape
end FixedPoint.Draft
