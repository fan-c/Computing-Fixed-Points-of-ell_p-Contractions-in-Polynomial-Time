import FixedPoint.SplitArithmetic

/-! Deterministic dyadic splitting using CDF reads. A common subdivision
is used to prove correctness of all possible comparisons. It does not
occur in the predicate that decides which children to visit. -/
noncomputable section
open Finset
namespace FixedPoint
namespace Partition.Rule
variable {A : Type} [Fintype A] (p : Rule A)

def test (read : ℝ → ℝ) (d : ℕ) (x : ℝ) :=
  1/p.R < read (x+p.B*(width d/2)) - read (x-p.B*(width d/2)) ∨
    |p.m-x|-width d/2 < p.K*width d

def Agrees (read : ℝ → ℝ) :=
  ∀ d x, x-p.B*(width d/2) ∈ windows p.B p.H 0 1 →
    x+p.B*(width d/2) ∈ windows p.B p.H 0 1 →
    (p.heavy d x ↔ p.test read d x)

theorem generate (read : ℝ → Scalar ℝ) (faithful : p.Agrees (fun x => (read x).val)) (fuel d : ℕ) (hd : d ≤ p.H) (budget : p.H = d+fuel)
    (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (len : r-l = width d)
    (mem : windows p.B fuel l r ⊆ windows p.B p.H 0 1) :
    ∃ t : Tree p.valid p.heavy p.H d l r, Split.strip t.leaves =
      (Split.run p.B p.K p.R p.m read fuel d l r hl hr len).val := by
  induction fuel generalizing d l r with
  | zero =>
    let C : Tile := ⟨(l+r)/2,width d/2,⟨by linarith [positive d],by linarith [positive d]⟩,
      half_pos (positive d), True⟩
    have hs : C.small p.B p.r p.ζ := by
      apply Tile.small_of_depth (zero_lt_one.trans_le p.hb) p.hr p.hz
      intro _
      change 2*(width d/2) ≤ width p.H
      rw [show p.H = d by omega]
      exact le_of_eq (by ring)
    have hm : (fun a => flag (C.W p.B (p.u a))) = fun _ => (0:ℝ) := by
      funext a
      exact flag_no (fun h => h.1 trivial)
    have h : p.valid C := by
      refine ⟨hs,fun h => False.elim (h trivial),?_,fun h => False.elim (h trivial)⟩
      rw [hm,Law.const]
      exact div_nonneg zero_le_one (by linarith [p.hR,p.hk])
    refine ⟨Tree.single C h (by dsimp [C];linarith) (by dsimp [C];linarith),?_⟩
    rw [Split.run]
    rfl
  | succ fuel ih =>
    let x := (l+r)/2
    have hx : x ∈ Set.Icc (0:ℝ) 1 := by
      unfold x;constructor <;> linarith [positive d]
    have a : l = x-width d/2 := by unfold x;linarith
    have b : r = x+width d/2 := by unfold x;linarith
    rw [windows] at mem
    obtain ⟨bm,wm⟩ := union_subset_iff.mp mem
    obtain ⟨lm,rm⟩ := union_subset_iff.mp wm
    have htest : p.heavy d x ↔ p.test (fun y => (read y).val) d x := faithful d x
      (by rw [← len];exact bm (by simp [borders,x]))
      (by rw [← len];exact bm (by simp [borders,x]))
    have hcomp : (Split.compare p.B p.K p.R p.m read (width d) x).val = true ↔
        p.test (fun y => (read y).val) d x := Split.compare_eq _ _ _ _ _ _ _
    by_cases test : p.test (fun y => (read y).val) d x
    · have c : width (d+1) = width d/2 := by unfold width;rw [pow_succ];ring
      obtain ⟨u,hu⟩ := ih (d+1) (by omega) (by omega) l x hl hx.2 (by linarith) lm
      obtain ⟨v,hv⟩ := ih (d+1) (by omega) (by omega) x r hx.1 hr (by linarith) rm
      refine ⟨u.branch v (by omega) (htest.mpr test) a b,?_⟩
      rw [Split.run]
      simp only
      rw [if_pos (hcomp.mpr test)]
      exact congrArg₂ Chain.join hu hv
    · let C : Tile := ⟨x,width d/2,hx,half_pos (positive d),False⟩
      have hh := not_or.mp (mt htest.mp test)
      have h : p.valid C := by
        refine ⟨fun h => False.elim h,fun _ => ?_,?_,?_⟩
        · change p.K * (2*(width d/2)) ≤ |p.m-x|-width d/2
          rw [show 2*(width d/2) = width d by ring]
          exact le_of_not_gt hh.2
        · have he : (fun a => flag (C.W p.B (p.u a))) =
              fun a => flag (|p.u a-x| ≤ p.B*width d/2) := by
            funext i
            simp [C,Tile.W,window,mul_div_assoc]
          rw [he]
          exact le_of_not_gt hh.1
        · intro _
          change x-p.B*(width d/2) ∈ _ ∧ x+p.B*(width d/2) ∈ _
          rw [← len]
          exact ⟨bm (by simp [borders,x]),bm (by simp [borders,x])⟩
      refine ⟨Tree.single C h a b,?_⟩
      rw [Split.run]
      simp only
      rw [if_neg (mt hcomp.mp test)]
      rfl

theorem certified (read : ℝ → Scalar ℝ) (faithful : p.Agrees (fun x => (read x).val))
    (hH : 1 ≤ (p.H:ℝ)) :
    let r := Split.root p.B p.K p.R p.m read p.H
    (∀ i, i < r.val.n → p.valid (r.val.tile i)) ∧ (r.val.n:ℝ) ≤ 5*p.H*p.B*p.R := by
  obtain ⟨t,e⟩ := p.generate read faithful p.H 0 (Nat.zero_le _) (by omega)
    0 1 le_rfl le_rfl (by simp [width]) (Finset.Subset.refl _)
  dsimp only [Split.root]
  rw [← e]
  exact ⟨t.leaves.good,p.count t hH⟩

def partition (read : ℝ → Scalar ℝ) (faithful : p.Agrees (fun x => (read x).val))
    (hH : 1 ≤ (p.H:ℝ)) :
    {c : Chain p.valid 0 1 // (c.n:ℝ) ≤ 5*p.H*p.B*p.R} :=
  let h := p.certified read faithful hH
  ⟨(Split.root p.B p.K p.R p.m read p.H).val.retest p.valid h.1,h.2⟩
end Partition.Rule

namespace Store
open Partition
variable {J : Type} [Fintype J] [Nonempty J] {P : Problem J} {b t : State J} {n q : ℕ}
    (a : Store P b n)

theorem reads (h : Cuts b q t) (all : ∀ j x, x ∈ windows P.B P.H 0 1 → t.separates j x)
    (m : J → ℝ) (j : J) (R : ℝ) (hR : P.K ≤ R) :
    (P.rule t m j R hR).Agrees (a.axis j).read := by
  intro d x hl hr
  have sep₁ : t.separates j (x-P.B*(width d/2)) := all j _ hl
  have sep₂ : t.separates j (x+P.B*(width d/2)) := all j _ hr
  have pos := mul_nonneg (by linarith [P.B_four] : 0 ≤ P.B) (half_pos (positive d)).le
  have e := t.interval j _ _ sep₁ sep₂ (by linarith)
  unfold Partition.Rule.heavy Partition.Rule.test
  rw [(a.models j).correct,(a.models j).correct,← h.cdf,← h.cdf]
  simp only [Problem.rule]
  rw [← e]
  have he : (fun i => flag (|t.center.u j i-x| ≤ P.B*width d/2)) =
      (fun i => flag (x-P.B*(width d/2) ≤ t.center.u j i ∧
        t.center.u j i ≤ x+P.B*(width d/2))) := by
    funext i
    apply congrArg flag
    apply propext
    rw [abs_le]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  rw [he]

def make (h : Cuts b q t) (all : ∀ j x, x ∈ windows P.B P.H 0 1 → t.separates j x)
    (m : J → ℝ)
    (hm : ∀ j q, (t.w j).avg (fun u => flag (side (m j) (t.center.u j u) ≠ q)) = 1/2) :
    {s : Partitions P t // s.m = m} := by
  let c := fun j => (P.rule t m j P.K le_rfl).partition (a.axis j).measure
    (a.reads h all m j P.K le_rfl) P.H_one
  let f := fun j => (P.rule t m j P.N P.N_ge).partition (a.axis j).measure
    (a.reads h all m j P.N P.N_ge) P.H_one
  refine ⟨⟨m,hm,fun j => (c j).val,fun j => (f j).val,
    fun j => Nat.le_floor (c j).property,fun j => ?_⟩,rfl⟩
  have hb : ((f j).val.n:ℝ) ≤ 5*P.H*P.B*P.N := (f j).property
  have e : 1 ≤ (P.H:ℝ)*P.B*P.N := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le P.H_one (by linarith [P.B_four])) (by linarith [P.N_four])
  apply Nat.le_floor
  rw [Nat.cast_succ]
  linarith

end Store
end FixedPoint
