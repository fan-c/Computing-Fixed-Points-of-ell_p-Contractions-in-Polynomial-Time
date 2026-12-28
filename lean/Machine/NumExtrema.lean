import Machine.NumRows

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset Check
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {u : Point S} {i m : ℕ} {g : Bundle (p:=p) P w} {order : Ranks a m g.c.A}
  {k : g.c.A}

def lower (v : Point S) (j : ℕ) := cell v "1/lo" j 0
def upper (v : Point S) (j : ℕ) := cell v "1/hi" j 0

structure Encloses (p : Env S) [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
    {w : Fin p.x.d → Raw} (g : Bundle (p:=p) P w)
    {m : ℕ} {a : Point S} (order : Ranks a m g.c.A) (i : ℕ) (j : Fin p.x.d) (l r : ℚ) : Prop where
  low : (g.box j).l ≤ l
  high : (r:ℝ) ≤ (g.box j).r
  left : bitsOK p.W l
  right : bitsOK p.W r
  inside : ∀ k, order.position k < i → (l:ℝ) ≤ g.x k j ∧ g.x k j ≤ r

section
variable {j : Fin p.x.d} {l r : ℚ}
theorem Encloses.zero (g : Bundle (p:=p) P w) (order : Ranks a m g.c.A) (j : Fin p.x.d) :
    Encloses p g order 0 j 1 0 :=
  ⟨by rw [Rat.cast_one];exact (g.cube _ _).2,by rw [Rat.cast_zero];exact (g.cube _ _).1,
    fit_one _,fit_zero _,fun _ h => by omega⟩

theorem Encloses.drop (h : Encloses p g order i j l r)
    (lt : i < m) (no : ¬ accepted a i) : Encloses p g order (i+1) j l r := by
  refine ⟨h.low,h.high,h.left,h.right,?_⟩
  intro k hk
  have ne : order.position k ≠ i := fun e => no ((order.exact i lt).mpr ⟨k,e⟩)
  exact h.inside _ (by omega)

theorem Encloses.extend (h : Encloses p g order i j l r) {q : ℚ}
    (pos : order.position k = i) (value : (q:ℝ) = g.x k j) (ok : bitsOK p.W q) :
    Encloses p g order (i+1) j (min l q) (max r q) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Rat.cast_min,value]
    exact le_min h.low ((g.lo j).property k)
  · rw [Rat.cast_max,value]
    exact max_le h.high (neg_le_neg_iff.mp ((g.hi j).property k))
  · rw [min_def];split <;> first | exact h.left | exact ok
  · rw [max_def];split <;> first | exact h.right | exact ok
  intro b hb
  rw [Rat.cast_min,Rat.cast_max,value]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with e|e
  · rw [order.inject (e.trans pos.symm)]
    exact ⟨min_le_right _ _,le_max_right _ _⟩
  exact ⟨(min_le_left _ _).trans (h.inside b e).1,(h.inside b e).2.trans (le_max_left _ _)⟩

theorem Encloses.endpoints (h : Encloses p g order m j l r) :
    (l:ℝ) = (g.box j).l ∧ (r:ℝ) = (g.box j).r :=
  ⟨le_antisymm (h.inside (g.lo j).val (order.bound _)).1 h.low,
    le_antisymm h.high (h.inside (g.hi j).val (order.bound _)).2⟩

end

def edgeKeys := ["j","1/lo","1/hi"]
def startEdges := block [put "lo" (r "j") 1,put "hi" (r "j") 0]
def initKeys := ["hit","kept"] ++ edgeKeys

omit [NeZero p.x.d] in
theorem initEdges (h : p.x.d ≤ p.K) (dim : num a "d" = p.x.d) :
    ∃ v, Front p resetScreen a v ∧ Same a v initKeys ∧ num v "hit" = 0 ∧ num v "kept" = 0 ∧
      ∀ j : Fin p.x.d, lower v j.val = 1 ∧ upper v j.val = 0 := by
  let z := (a.set "hit" 0).set "kept" 0
  let R (i : ℕ) (v : Point S) := Same z v edgeKeys ∧
    ∀ j, j < i → lower v j = 1 ∧ upper v j = 0
  have start : R 0 z := ⟨Same.refl _,fun _ h => by omega⟩
  have len : ⌊val z.mem (r "d")⌋₊ = p.x.d := by
    change ⌊num a "d"⌋₊ = _
    rw [dim,Nat.floor_natCast]
  have body (i : ℕ) (_ : i < p.x.d) (u : Point S) (pre : R i u) :
      ∃ v, Runs p startEdges (u.set "j" i) v ∧ R (i+1) v := by
    let b := u.set "j" i
    let v := (b.write ⟨"1/lo",i,0,0⟩ 1).write ⟨"1/hi",i,0,0⟩ 0
    have run : Runs p startEdges b v :=
      .cons (Runs.put (Nat.floor_natCast _) rfl rfl rfl (fit_one _))
        (.cons (Runs.put (Nat.floor_natCast _) rfl rfl rfl (fit_zero _)) .skip)
    refine ⟨v,run,((pre.1.set (s:="j") (by decide) _).write
      (s:="1/lo") (by decide) _ _ _).write (by decide) _ _ _,?_⟩
    intro j hj
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|e
    · subst j;simp [lower,upper,v,afterWrite]
    simpa [lower,upper,v,b,afterWrite,afterSet,e.ne] using pre.2 _ e
  obtain ⟨v,run,fr,state⟩ := iterate (s:="j") (R:=R) len h start body
  refine ⟨v,.cons (.set rfl (fit_zero _)) (.cons (.set rfl (fit_zero _)) (.cons run .nil)),
    ?_,fr.num _ (by decide),fr.num _ (by decide),fun j => state _ j.isLt⟩
  exact (((Same.refl a).set (s:="hit") (by decide) _).set (s:="kept")
    (by decide) _).trans (fr.more (by decide))

theorem absoluteWidth {n : ℕ} {x : ℝ} (h : Short n x) : Short n |x| := by
  rcases le_total 0 x with e|e
  · rwa [abs_of_nonneg e]
  rw [abs_of_nonpos e];exact h.neg

def normVal (g : Bundle (p:=p) P w) (k : g.c.A) :=
  partialAt (Equiv.refl (Fin p.x.d)) (fun j => |discount p P (g.x k) j|)

theorem normWidth (level : ℕ) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (g : Bundle (p:=p) P w) (k : g.c.A) (i : ℕ) :
    Short ((scaleD p P level).W 3) (normVal (p:=p) g k i) := by
  apply partialBound (l:=2) _ _ _ (Tariff.Signed.fits P).dim
  intro j
  exact (absoluteWidth (discountWidth level eps stock (g.grid k) j)).up (Nat.le_add_right _ _)

end FixedPoint.Online.Proof.Walk
