import FixedPoint.OpScans

noncomputable section
open Finset
namespace FixedPoint.Tariff

variable {b : Size} {R : Ports} {k l : ℕ} {I : Type}

theorem Size.pow (b : Size) : b.H ≤ 2^b.H := Nat.lt_two_pow_self.le

namespace Can

def existsFlag [Fintype I] {p : I → Prop} (h : Fintype.card I ≤ b.H)
    (a : ∀ i, Can b R k (flag (p i))) :
    Can b R (k+3) (flag (∃ i, p i)) := by
  classical
  have e : (∃ i, p i) ↔ 0 < ∑ i, flag (p i) := by
    constructor
    · rintro ⟨i,hi⟩
      exact sum_pos' (fun j _ => by unfold flag;split <;> norm_num)
        ⟨i,mem_univ _,by simp [flag,hi]⟩
    · intro g
      by_contra! hn
      simp [flag,hn] at g
  rw [e]
  simpa using (Can.zero.lt (Can.total h a))

def two : Can b R 0 2 := numeral 2 (by decide)
def half : Can b R 1 (1/2) := one.div two

/-- The rank of each key is a sum of strict comparison bits. The inner
and outer loops may each have as many iterations as the key set. -/
def ordered {p : Profile} (n : p.keys.card ≤ b.H)
    (h : ∀ x ∈ p.marks, Can b R k x) (i : ℕ) : Can b R (max k 2+7) (p.edge i) := by
  have key (x : ↥p.keys) : Can b R k x.val := by
    have a := x.property
    simp only [Profile.keys,mem_insert,mem_filter] at a
    by_cases e : x.val = 0
    · rw [e];exact zero.up (Nat.zero_le _)
    by_cases l : x.val = 1
    · rw [l];exact one.up (Nat.zero_le _)
    exact h _ ((a.resolve_left e).resolve_left l).1
  have f : Fintype.card ↥p.keys ≤ b.H := by simpa using n
  have rank (x : ↥p.keys) :
      Can b R (k+3) ((p.ranks.val x : ℕ) : ℝ) := by
    have u : Can b R (k+3) (∑ y : ↥p.keys, flag (y.val < x.val)) :=
      total (k := k+1) f fun y => by simpa using (key y).lt (key x)
    have eq : (∑ y : ↥p.keys, flag (y.val < x.val)) =
        (((p.keys.filter (fun y => y < x.val)).card : ℕ) : ℝ) := by
      have a := Finset.sum_attach p.keys (fun y => flag (y < x.val))
      rw [Finset.attach_eq_univ] at a
      apply a.trans
      simp [flag]
    exact eq ▸ u
  unfold Profile.edge
  split
  · next hi =>
    let j : Fin p.keys.card := ⟨i,hi⟩
    change Can b R _ (p.node j)
    rw [← p.ordered_eq]
    have idx : Can b R 2 j.val := Can.nat _ (hi.le.trans n)
    unfold Profile.orderedKeys
    simp only [Scalar.bind,Scalar.table,Scalar.sum]
    apply Can.up (k := max (max (k+3) 2+1) (max k 0)+1+2) _ (by omega)
    apply total f
    intro x
    have c := ((rank x).eq idx).test (key x) Can.zero
    simpa using c
  · exact one.up (Nat.zero_le _)

end Can

/-- A finite materialization. Every entry has a derivation in the same
initial frame, so repeated expressions can only be shared in later phases. -/
structure Material (b : Size) (R : Ports) (k : ℕ) (I : Type) [Fintype I]
    (f : I → ℝ) where
  n : ℕ
  entries : ∀ i, Steps b R (f i) n
  bound : Fintype.card I*n ≤ b.H^k

def materialize [Fintype I] {f : I → ℝ}
    (n : Fintype.card I ≤ b.H^l) (h : ∀ i, Can b R k (f i)) :
    Material b R (l+k) I f :=
  ⟨_,h,by rw [pow_add];exact Nat.mul_le_mul_right _ n⟩

def material [Fintype I] {f : I → ℝ}
    (n : Fintype.card I ≤ b.H) (h : ∀ i, Can b R k (f i)) :
    Material b R (1+k) I f := materialize (l := 1) (by simpa using n) h

end FixedPoint.Tariff
