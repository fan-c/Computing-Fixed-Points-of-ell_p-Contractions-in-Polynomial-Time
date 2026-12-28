import Machine.NumScreen

/-! Splitting closed interval endpoints affects no area.  The local
slope identity extends to the entire CDF by an induction over pieces. -/
noncomputable section
namespace FixedPoint.Online.Proof.Slices
open One.Paper Bits.Signed Bits
variable {m n i w : ℕ} {c : Curve m} {u : Raw} {x : ℝ}

def Curve.rep (c : Curve m) (u : Raw) := ∀ i, i < m → ∀ l r : ℝ, c.e i ≤ l → l ≤ r →
  r ≤ c.e (i+1) → u.Z*u.p.F r-u.Z*u.p.F l = c.u i*(r-l)

theorem fromArea (h : ∀ x ∈ Set.Icc (0:ℝ) 1, c.area x = u.Z*u.p.F x) : c.rep u := by
  intro i hi l r a b d
  have point (z : ℝ) (p : c.e i ≤ z) (q : z ≤ c.e (i+1)) :
      u.Z*u.p.F z - c.area (c.e i) = c.u i*(z-c.e i) := by
    rw [← h z ⟨(c.inside hi.le).1.trans p,q.trans (c.inside hi).2⟩]
    simpa [Curve.cdf] using c.segment (b:=0) hi p q
  linear_combination point r (a.trans b) d - point l a (b.trans d)

theorem Curve.rep.area (h : c.rep u) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    c.area x = u.Z*u.p.F x := by
  have h0 : c.area 0 = u.Z*u.p.F 0 := by
    simpa [Curve.cdf,u.p.zero] using (c.zero (b:=0))
  have go (j : ℕ) (hj : j ≤ m) (y : ℝ) (lo : 0 ≤ y) (hi : y ≤ c.e j) :
      c.area y = u.Z*u.p.F y := by
    induction j generalizing y with
    | zero =>
      rw [c.first] at hi
      rw [le_antisymm hi lo];exact h0
    | succ j ih =>
      rcases le_total y (c.e j) with e|e
      · exact ih (by omega) _ lo e
      have prev := ih (by omega) _ (c.inside (show j ≤ m by omega)).1 le_rfl
      have seg := c.segment (b:=0) hj e hi
      simp only [Curve.cdf,zero_mul,add_zero] at seg
      linear_combination seg + prev - h j hj (c.e j) y le_rfl e hi
  exact go m le_rfl x hx.1 (by rw [c.last];exact hx.2)

def Curve.knot (c : Curve m) (x : ℝ) := ∃ i, i ≤ m ∧ c.e i = x

theorem Curve.hit (c : Curve m) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ i, i ≤ m ∧ x ≤ c.e i ∧ ∀ j, j < i → c.e j < x := by
  have h : ∃ j, j ≤ m ∧ x ≤ c.e j := ⟨m,le_rfl,by rw [c.last];exact hx.2⟩
  classical
  have z := Nat.find_spec h
  exact ⟨_,z.1,z.2,fun j l => lt_of_not_ge fun r =>
    Nat.find_min h l ⟨l.le.trans z.1,r⟩⟩

theorem Curve.knot.noCross (h : c.knot x) (hi : i < m) :
    x ≤ c.e i ∨ c.e (i+1) ≤ x := by
  obtain ⟨j,hj,rfl⟩ := h
  rcases le_or_gt j i with l|l
  · exact .inl (c.ordered l hi.le)
  · exact .inr (c.ordered l hj)

def newEdge (c : Curve m) (i : ℕ) (x : ℝ) (j : ℕ) :=
  if j ≤ i then c.e j else if j = i+1 then x else c.e (j-1)
def source (i j : ℕ) := if j ≤ i then j else j-1

theorem source_lt (hi : i < m) {j : ℕ} (hj : j < m+1) : source i j < m := by
  unfold source;split <;> omega

theorem splitSegment (hi : i < m) (a : c.e i < x) (b : x < c.e (i+1))
    {j : ℕ} (hj : j < m+1) :
    c.e (source i j) ≤ newEdge c i x j ∧
      newEdge c i x j < newEdge c i x (j+1) ∧
      newEdge c i x (j+1) ≤ c.e (source i j+1) := by
  rcases lt_trichotomy j i with e|rfl|e
  · simp only [source,newEdge,if_pos e.le,if_pos (show j+1 ≤ i by omega)]
    exact ⟨le_rfl,c.step _ (by omega),le_rfl⟩
  · simp [source,newEdge,a,b.le]
  rcases eq_or_lt_of_le (show i+1 ≤ j by omega) with rfl|d
  · simp [source,newEdge,b,a.le,show ¬i+1+1 ≤ i by omega]
  rw [source,if_neg (by omega),newEdge,if_neg (by omega),if_neg (by omega),
    newEdge,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel,
    Nat.sub_add_cancel (by omega)]
  exact ⟨le_rfl,by simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using c.step (j-1) (by omega),le_rfl⟩

def refineAt (c : Curve m) (i : ℕ) (x : ℝ) (hi : i < m)
    (a : c.e i < x) (b : x < c.e (i+1)) : Curve (m+1) where
  e := newEdge c i x
  u j := c.u (source i j)
  first := by simp [newEdge,c.first]
  last := by
    unfold newEdge
    rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel,c.last]
  step j hj := (splitSegment hi a b hj).2.1
  positive _ hj := c.positive _ (source_lt hi hj)

theorem refine_rep (h : c.rep u) (hi : i < m) (a : c.e i < x) (b : x < c.e (i+1)) :
    (refineAt c i x hi a b).rep u := by
  intro j hj l r lo mid high
  obtain ⟨f,_,v⟩ := splitSegment hi a b hj
  exact h _ (source_lt hi hj) l r (f.trans lo) mid (high.trans v)

theorem refine_old (hi : i < m) (a : c.e i < x) (b : x < c.e (i+1))
    {y : ℝ} (h : c.knot y) : (refineAt c i x hi a b).knot y := by
  obtain ⟨j,hj,rfl⟩ := h
  by_cases e : j ≤ i
  · exact ⟨j,by omega,by simp [refineAt,newEdge,e]⟩
  exact ⟨j+1,by omega,by
    change newEdge c i x (j+1) = _
    rw [newEdge,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]⟩

theorem refine_new (hi : i < m) (a : c.e i < x) (b : x < c.e (i+1)) :
    (refineAt c i x hi a b).knot x :=
  ⟨i+1,by omega,by simp [refineAt,newEdge]⟩

theorem refine_marks (hi : i < m) (a : c.e i < x) (b : x < c.e (i+1))
    {marks : Finset ℝ} (old : ∀ j, 0 < j → j < m → c.e j ∈ marks) (hx : x ∈ marks) :
    ∀ j, 0 < j → j < m+1 → (refineAt c i x hi a b).e j ∈ marks := by
  intro j lo top
  change newEdge c i x j ∈ marks
  unfold newEdge
  split_ifs <;> first | exact hx | apply old <;> omega

theorem refine_width (h : Width c w) (s : Short w x)
    (hi : i < m) (a : c.e i < x) (b : x < c.e (i+1)) :
    Width (refineAt c i x hi a b) w := by
  refine ⟨?_,fun _ hj => h.heights _ (source_lt hi hj)⟩
  intro j hj
  change Short w (newEdge c i x j)
  unfold newEdge
  split_ifs <;> first | exact s | apply h.edges;omega

end FixedPoint.Online.Proof.Slices
