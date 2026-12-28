import FixedPoint.Tiles

/-! Ordered lists of closed intervals. Adjacent intervals share one endpoint,
which may be assigned to either coarse interval for polynomial evaluation. -/
noncomputable section
namespace FixedPoint
structure Chain (ok : Tile → Prop) (l r : ℝ) where
  n : ℕ
  pos : 0 < n
  edge : ℕ → ℝ
  tile : ℕ → Tile
  start : edge 0 = l
  finish : edge n = r
  good : ∀ i, i < n → ok (tile i)
  lo : ∀ i, i < n → edge i = (tile i).c - (tile i).h
  hi : ∀ i, i < n → edge (i+1) = (tile i).c + (tile i).h

namespace Chain
variable {ok : Tile → Prop} {l m r : ℝ}

def one (C : Tile) (h : ok C) (hl : l = C.c-C.h) (hr : r = C.c+C.h) : Chain ok l r where
  n := 1
  pos := by decide
  edge i := if i = 0 then l else r
  tile _ := C
  start := rfl
  finish := rfl
  good _ _ := h
  lo i hi := by rw [if_pos (by omega : i = 0)];exact hl
  hi i _ := by simp [hr]

def join (u : Chain ok l m) (v : Chain ok m r) : Chain ok l r where
  n := u.n+v.n
  pos := by have := u.pos;omega
  edge i := if i < u.n then u.edge i else v.edge (i-u.n)
  tile i := if i < u.n then u.tile i else v.tile (i-u.n)
  start := by rw [if_pos u.pos,u.start]
  finish := by rw [if_neg (by omega : ¬ u.n+v.n < u.n),Nat.add_sub_cancel_left,v.finish]
  good i hi := by
    split
    · exact u.good i (by assumption)
    · exact v.good _ (by omega)
  lo i hi := by
    split
    · exact u.lo i (by assumption)
    · exact v.lo _ (by omega)
  hi i hi := by
    by_cases h : i < u.n
    · rw [if_pos h,←u.hi i h]
      split
      · rfl
      · rw [show i+1 = u.n by omega,Nat.sub_self,v.start,u.finish]
    · rw [if_neg h,if_neg (by omega : ¬ i+1 < u.n),show i+1-u.n=i-u.n+1 by omega]
      exact v.hi _ (by omega)

variable (u : Chain ok l r)

theorem inc {i : ℕ} (h : i < u.n) : u.edge i < u.edge (i+1) := by
  rw [u.lo _ h,u.hi _ h]
  linarith [(u.tile i).pos]

theorem mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ u.n) : u.edge i ≤ u.edge j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (ih (by omega)).trans (u.inc (by omega)).le

theorem bounded {i : ℕ} (hi : i ≤ u.n) : u.edge i ∈ Set.Icc l r :=
  ⟨u.start.ge.trans (u.mono (Nat.zero_le _) hi),(u.mono hi le_rfl).trans u.finish.le⟩

theorem cover {x : ℝ} (hx : x ∈ Set.Icc l r) : ∃ i < u.n, (u.tile i).fits x := by
  have ex : ∃ i : ℕ, i < u.n ∧ x ≤ u.edge (i+1) :=
    ⟨u.n-1,by have := u.pos;omega,by rw [Nat.sub_add_cancel u.pos,u.finish];exact hx.2⟩
  let i := Nat.find ex
  obtain ⟨hi,hr⟩ := Nat.find_spec ex
  have hl : u.edge i ≤ x := by
    by_cases h : i = 0
    · rw [h,u.start]; exact hx.1
    by_contra! he
    have ht : i-1 < u.n ∧ x ≤ u.edge (i-1+1) := by
      change i < u.n at hi
      exact ⟨by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)];exact he.le⟩
    exact Nat.find_min ex (by change i-1 < i;omega) ht
  refine ⟨i,hi,abs_le.mpr ?_⟩
  change x ≤ u.edge (i+1) at hr
  rw [u.lo i hi] at hl
  rw [u.hi i hi] at hr
  constructor <;> linarith

end Chain
end FixedPoint
