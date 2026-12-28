import FixedPoint.Scales

/-! Turn the partitions into the data consumed by the EAH games. Padded
indices repeat a real endpoint. Each distinct coarse tile has a single tag. -/
noncomputable section
namespace FixedPoint
variable {J : Type} [Fintype J] [Nonempty J] {P : Problem J} {b t : State J}

namespace Partitions
open scoped Classical

/-- Least matching index. Missing labels map to zero. -/
def lookup {n : ℕ} (hn : 0 < n) (f : Fin n → Tile) (v : Tile) : Fin n :=
  let s := Finset.univ.filter (fun i => f i = v)
  if h : s.Nonempty then s.min' h else ⟨0,hn⟩

theorem lookup_eq {n : ℕ} (hn : 0 < n) (f : Fin n → Tile) {v : Tile}
    (h : ∃ i, f i = v) : f (lookup hn f v) = v := by
  let s := Finset.univ.filter (fun i => f i = v)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  unfold lookup
  dsimp only
  rw [dif_pos hs]
  exact (Finset.mem_filter.mp (Finset.min'_mem s hs)).2

variable (s : Partitions P t)
def atEdge (j : J) (i : ℕ) : Fin P.ne :=
  ⟨min i (s.fine j).n,lt_of_le_of_lt (min_le_right _ _) (s.fit j)⟩
def v (j : J) (e : Fin P.ne) := (s.fine j).edge (min e.val (s.fine j).n)
theorem bounded (j : J) (e : Fin P.ne) : s.v j e ∈ Set.Icc (0:ℝ) 1 :=
  (s.fine j).bounded (min_le_right _ _)
theorem edge_eq (j : J) (i : ℕ) (hi : i ≤ (s.fine j).n) :
    s.v j (s.atEdge j i) = (s.fine j).edge i := by simp [v,atEdge,min_eq_left hi]
def select (j : J) (e : Fin P.ne) := Nat.find ((s.coarse j).cover (s.bounded j e))
def tile (j : J) (e : Fin P.ne) := (s.coarse j).tile (s.select j e)
theorem chosen (j : J) (e : Fin P.ne) :
    s.select j e < (s.coarse j).n ∧ (s.tile j e).fits (s.v j e) :=
  Nat.find_spec ((s.coarse j).cover (s.bounded j e))
theorem valid (j : J) (e : Fin P.ne) : (P.rule t s.m j P.K le_rfl).valid (s.tile j e) :=
  (s.coarse j).good _ (s.chosen j e).1

def grid : Grid P t.center t.w (Fin P.ne) where
  B := P.B
  K := P.K
  T := (Fintype.card J:ℝ)*P.ne
  hB := P.B_ge
  hK := P.K_ge
  hT := mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast P.ne_pos)
  v := s.v
  ends := s.bounded
  C := s.tile
  fit j e := (s.chosen j e).2
  m := s.m
  median j q := (s.balanced j q).le
  dist j e := (s.valid j e).2.1
  small j e := (s.valid j e).1
  light j e := (s.valid j e).2.2.1

def labels : Labels s.grid (Fin P.nc) := by
  have nc : 0 < P.nc := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact (s.coarse j).pos.trans_le (s.short j)
  let table (j : J) (c : Fin P.nc) := (s.coarse j).tile c.val
  have tab (j : J) (e : Fin P.ne) : ∃ c, table j c = s.grid.C j e :=
    ⟨⟨s.select j e,(s.chosen j e).1.trans_le (s.short j)⟩,rfl⟩
  refine ⟨fun j e => lookup nc (table j) (s.grid.C j e),
    fun j c => lookup P.ne_pos (s.grid.C j) (table j c),?_,?_⟩
  · intro j e f he;exact congrArg (lookup nc (table j)) he
  · intro j e
    dsimp only
    rw [lookup_eq nc (table j) (tab j e)]
    exact lookup_eq P.ne_pos (s.grid.C j) ⟨e,rfl⟩

def axes : Axes s.grid where
  n j := (s.fine j).n
  atIndex := s.atEdge
  start j := (s.edge_eq j 0 (Nat.zero_le _)).trans (s.fine j).start
  finish j := (s.edge_eq j _ le_rfl).trans (s.fine j).finish
  inc j k hk := lt_of_eq_of_lt (s.edge_eq j _ hk.le)
    (lt_of_lt_of_eq ((s.fine j).inc hk) (s.edge_eq j (k+1) hk).symm)

def region (k : J → ℕ) (hk : ∀ j, k j < s.axes.n j) : Region s.grid where
  I := s.axes.box k
  fine j := (s.fine j).tile (k j)
  lo j := (s.edge_eq j _ (hk j).le).trans ((s.fine j).lo _ (hk j))
  hi j := (s.edge_eq j (k j+1) (hk j)).trans ((s.fine j).hi _ (hk j))
  small j := ((s.fine j).good _ (hk j)).1

theorem active : (Fintype.card s.grid.Active:ℝ) ≤ s.grid.T := by
  have h : Fintype.card s.grid.Active ≤ Fintype.card (J × Fin P.ne) :=
    Fintype.card_subtype_le _
  rw [Fintype.card_prod,Fintype.card_fin] at h
  change _ ≤ (Fintype.card J:ℝ)*P.ne
  exact_mod_cast h

def layout [DecidableEq J] (r : Subdivision b t) : Layout P b where
  t := t
  split := r
  a := t.center
  rep := t.centered
  ne := P.ne
  nc := P.nc
  g := s.grid
  labels := s.labels
  ax := s.axes
  cell := s.region
  box _ _ := rfl
  active := s.active
  hK := rfl
  size := P.coarse_bound
  hT := by
    change (Fintype.card J:ℝ) * P.ne ≤ 8*Fintype.card J*P.H*P.B*P.N
    exact (mul_le_mul_of_nonneg_left P.fine_bound (Nat.cast_nonneg _)).trans_eq (by ring)
  light k hk j := ((s.fine j).good _ (hk j)).2.2.1

end Partitions

end FixedPoint
