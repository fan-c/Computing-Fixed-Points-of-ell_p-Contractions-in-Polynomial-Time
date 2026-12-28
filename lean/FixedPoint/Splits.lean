import FixedPoint.Chain
import FixedPoint.Counting

/-! Bookkeeping for the adaptive bisection. Each internal vertex is recorded
once, by its depth and center. Equal-depth vertices have disjoint interiors. -/
noncomputable section
open Finset
namespace FixedPoint.Partition
def width (k : ℕ) := (1/2:ℝ)^k
theorem positive (k : ℕ) : 0 < width k := by unfold width;positivity

structure Tree (ok : Tile → Prop) (bad : ℕ → ℝ → Prop) (H d : ℕ) (l r : ℝ) where
  leaves : Chain ok l r
  nodes : Finset (ℕ × ℝ)
  count : leaves.n = nodes.card + 1
  level : ∀ k x, (k,x) ∈ nodes → d ≤ k ∧ k < H ∧ bad k x
  inside : ∀ k x, (k,x) ∈ nodes → l ≤ x-width k/2 ∧ x+width k/2 ≤ r
  sep : ∀ k x y, (k,x) ∈ nodes → (k,y) ∈ nodes → x < y → width k ≤ y-x

namespace Tree
variable {ok : Tile → Prop} {bad : ℕ → ℝ → Prop} {H d : ℕ} {l m r : ℝ}

def single (C : Tile) (hh : ok C) (hl : l = C.c-C.h) (hr : r = C.c+C.h) :
    Tree ok bad H d l r where
  leaves := Chain.one C hh hl hr
  nodes := ∅
  count := rfl
  level := by simp
  inside := by simp
  sep := by simp

variable (u : Tree ok bad H (d+1) l m) (v : Tree ok bad H (d+1) m r)

def branch (hd : d < H) (hm : bad d m) (hl : l = m-width d/2) (hr : r = m+width d/2) :
    Tree ok bad H d l r where
  leaves := u.leaves.join v.leaves
  nodes := insert (d,m) (u.nodes ∪ v.nodes)
  count := by
    have dis : Disjoint u.nodes v.nodes := by
      rw [Finset.disjoint_left]
      rintro ⟨k,x⟩ hu hv
      linarith [(u.inside k x hu).2,(v.inside k x hv).1,positive k]
    have fresh : (d,m) ∉ u.nodes ∪ v.nodes := by
      intro h
      rcases mem_union.mp h with h|h
      · exact Nat.not_succ_le_self _ (u.level d m h).1
      · exact Nat.not_succ_le_self _ (v.level d m h).1
    change u.leaves.n + v.leaves.n = _
    rw [card_insert_of_notMem fresh,card_union_of_disjoint dis,u.count,v.count]
    omega
  level k x h := by
    rcases mem_insert.mp h with e|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨le_rfl,hd,hm⟩
    rcases mem_union.mp h with h|h
    · exact ⟨Nat.le_of_succ_le (u.level k x h).1,(u.level k x h).2⟩
    · exact ⟨Nat.le_of_succ_le (v.level k x h).1,(v.level k x h).2⟩
  inside k x h := by
    rcases mem_insert.mp h with e|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨hl.le,hr.ge⟩
    rcases mem_union.mp h with h|h
    · exact ⟨(u.inside k x h).1, (u.inside k x h).2.trans (by linarith [positive d])⟩
    · exact ⟨le_trans (by linarith [positive d]) (v.inside k x h).1,(v.inside k x h).2⟩
  sep k x y hx hy h := by
    have lift : ∀ z, (k,z) ∈ insert (d,m) (u.nodes ∪ v.nodes) →
        (k = d ∧ z = m) ∨ (d < k ∧ ((k,z) ∈ u.nodes ∨ (k,z) ∈ v.nodes)) := by
      intro z hz
      rcases mem_insert.mp hz with hz|hz
      · exact Or.inl (Prod.mk.inj hz)
      rcases mem_union.mp hz with hz|hz
      · exact Or.inr ⟨(u.level k z hz).1,Or.inl hz⟩
      · exact Or.inr ⟨(v.level k z hz).1,Or.inr hz⟩
    rcases lift x hx with ⟨a,b⟩|⟨a,b⟩ <;> rcases lift y hy with ⟨c,e⟩|⟨c,e⟩
    · linarith
    · omega
    · omega
    rcases b with b|b <;> rcases e with e|e
    · exact u.sep k x y b e h
    · linarith [(u.inside k x b).2,(v.inside k y e).1]
    · linarith [(v.inside k x b).1,(u.inside k y e).2,positive k]
    · exact v.sep k x y b e h

end Tree

variable {A : Type} [Fintype A]

/-- The two cut tests. For the fine partition the spacing threshold may
remain K while the mass threshold tightens from 1/K to 1/N. -/
structure Rule (A : Type) [Fintype A] where
  μ : Law A
  u : A → ℝ
  m : ℝ
  B : ℝ
  r : ℝ
  ζ : ℝ
  K : ℝ
  R : ℝ
  hb : 1 ≤ B
  hr : 0 < r
  hz : 0 < ζ
  hk : 3 ≤ K
  hR : K ≤ R

/-- A finite common refinement used to justify all the mass tests. -/
def borders (B l r : ℝ) : Finset ℝ :=
  {(l+r)/2-B*((r-l)/2), (l+r)/2+B*((r-l)/2)}
def windows (B : ℝ) : ℕ → ℝ → ℝ → Finset ℝ
  | 0,l,r => borders B l r
  | n+1,l,r => borders B l r ∪ (windows B n l ((l+r)/2) ∪ windows B n ((l+r)/2) r)

namespace Rule
variable (p : Rule A)
def H := Params.depth p.B p.r p.ζ
def valid (C : Tile) := C.small p.B p.r p.ζ ∧ C.wellSpaced p.K p.m ∧
  p.μ.avg (fun a => flag (C.W p.B (p.u a))) ≤ 1/p.R ∧
  (¬C.last → C.c-p.B*C.h ∈ windows p.B p.H 0 1 ∧ C.c+p.B*C.h ∈ windows p.B p.H 0 1)
def heavy (k : ℕ) (x : ℝ) :=
  1/p.R < p.μ.avg (fun a => flag (|p.u a-x| ≤ p.B*width k/2)) ∨
      |p.m-x| - width k/2 < p.K*width k

theorem count (t : Tree p.valid p.heavy p.H 0 0 1) (hH : 1 ≤ (p.H:ℝ)) :
    (t.leaves.n:ℝ) ≤ 5*p.H*p.B*p.R := by
  have hr : 3 ≤ p.R := p.hk.trans p.hR
  have bound (k : ℕ) :
      ((t.nodes.filter (fun z => z.1 = k)).card:ℝ) ≤ (p.B+1)*p.R + 2*p.R+2 := by
    let s := t.nodes.filter (fun z => z.1 = k)
    let f (i : ↥s) := i.val.2
    have mem (i : ↥s) : (k,f i) ∈ t.nodes := by
      obtain ⟨h1,h2⟩ := mem_filter.mp i.property
      rw [←h2];exact h1
    have sep (i j : ↥s) (ne : i ≠ j) : width k ≤ |f i-f j| := by
      have h : f i ≠ f j := by
        intro he
        exact ne (Subtype.ext (Prod.ext ((mem_filter.mp i.property).2.trans
          (mem_filter.mp j.property).2.symm) he))
      rcases lt_or_gt_of_ne h with h|h
      · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
        exact t.sep k _ _ (mem i) (mem j) h
      · rw [abs_of_pos (sub_pos.mpr h)]
        exact t.sep k _ _ (mem j) (mem i) h
    have b := Params.coarse_splits f (positive k) (zero_le_one.trans p.hb)
      (by linarith : 0 < p.R) sep p.μ p.u p.m (fun i => by
        rcases (t.level _ _ (mem i)).2.2 with b|b
        · exact Or.inl b
        · exact Or.inr (b.trans_le (mul_le_mul_of_nonneg_right p.hR (positive k).le)))
    rw [Fintype.card_coe] at b
    exact b
  have he := card_eq_sum_card_fiberwise (s := t.nodes) (t := range p.H) (f := Prod.fst)
    (by rintro ⟨k,x⟩ hx;exact mem_range.mpr (t.level k x hx).2.1)
  have h := sum_le_sum (s := range p.H) (fun k _ => bound k)
  rw [sum_const,card_range,nsmul_eq_mul] at h
  rw [t.count,he,Nat.cast_add,Nat.cast_one,Nat.cast_sum,add_comm]
  exact (add_le_add le_rfl h).trans (Params.coarse_size p.hb hH hr)
/-- Subdivide exactly when an untruncated cell fails a test. -/
theorem grow (fuel d : ℕ) (hd : d ≤ p.H) (budget : p.H ≤ d+fuel)
    (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (len : r-l = width d)
    (mem : windows p.B fuel l r ⊆ windows p.B p.H 0 1) :
    Nonempty (Tree p.valid p.heavy p.H d l r) := by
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
    exact ⟨Tree.single C h (by dsimp [C];linarith) (by dsimp [C];linarith)⟩
  | succ fuel ih =>
    let x := (l+r)/2
    have hx : x ∈ Set.Icc (0:ℝ) 1 := by
      unfold x;constructor <;> linarith [positive d]
    have a : l = x-width d/2 := by unfold x;linarith
    have b : r = x+width d/2 := by unfold x;linarith
    by_cases e : d = p.H
    · let C : Tile := ⟨x,width d/2,hx,half_pos (positive d),True⟩
      have hs : C.small p.B p.r p.ζ := by
        apply Tile.small_of_depth (zero_lt_one.trans_le p.hb) p.hr p.hz
        intro _
        change 2*(width d/2) ≤ width p.H
        rw [e]; exact le_of_eq (by ring)
      have h : p.valid C := by
        refine ⟨hs,fun h => False.elim (h trivial),?_,fun h => False.elim (h trivial)⟩
        have hm : (fun a => flag (C.W p.B (p.u a))) = fun _ => (0:ℝ) := by
          funext i
          exact flag_no (fun h => h.1 trivial)
        rw [hm,Law.const]
        exact div_nonneg zero_le_one (by linarith [p.hR,p.hk])
      exact ⟨Tree.single C h a b⟩
    rw [windows] at mem
    obtain ⟨bm,wm⟩ := union_subset_iff.mp mem
    obtain ⟨lm,rm⟩ := union_subset_iff.mp wm
    by_cases heavy : p.heavy d x
    · have c : width (d+1) = width d/2 := by unfold width;rw [pow_succ];ring
      obtain ⟨u⟩ := ih (d+1) (by omega) (by omega) l x hl hx.2 (by linarith) lm
      obtain ⟨v⟩ := ih (d+1) (by omega) (by omega) x r hx.1 hr (by linarith) rm
      exact ⟨u.branch v (by omega) heavy a b⟩
    · let C : Tile := ⟨x,width d/2,hx,half_pos (positive d),False⟩
      have hh := not_or.mp heavy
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
      exact ⟨Tree.single C h a b⟩

theorem build (hH : 1 ≤ (p.H:ℝ)) :
    ∃ c : Chain p.valid 0 1, (c.n:ℝ) ≤ 5*p.H*p.B*p.R := by
  obtain ⟨t⟩ := p.grow p.H 0 (Nat.zero_le _) (by omega) 0 1 le_rfl le_rfl (by simp [width]) (Finset.Subset.refl _)
  exact ⟨t.leaves,p.count t hH⟩

end Rule
end FixedPoint.Partition
