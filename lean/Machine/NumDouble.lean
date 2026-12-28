import Machine.NumKnot

noncomputable section
namespace FixedPoint.Online.Proof.Slices
open One.Paper Bits.Signed Bits Cells Selection
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {c : Curve m} {x : ℝ}

variable {raw : Raw} {t : ℕ} {I : Interval} {M : Finset ℝ}

def covered (c : Curve m) (I : Interval) (i : ℕ) :=
  I.l ≤ c.e i ∧ c.e (i+1) ≤ I.r

instance (c : Curve m) (I : Interval) (i : ℕ) : Decidable (covered c I i) := by
  unfold covered;infer_instance

def doubled (c : Curve m) (I : Interval) : Curve m where
  e := c.e
  u i := if covered c I i then 2*c.u i else c.u i
  first := c.first
  last := c.last
  step := c.step
  positive i hi := by
    have h := c.positive _ hi
    split <;> positivity

theorem doubleRep (g : c.rep raw) (a : c.knot I.l) (b : c.knot I.r) :
    (doubled c I).rep (raw.step I) := by
  intro i hi l r u p v
  change c.e i ≤ l at u
  change r ≤ c.e (i+1) at v
  have sub := g i hi l r u p v
  have law (x : ℝ) : (raw.step I).Z*(raw.step I).p.F x =
      raw.Z*raw.p.F x + raw.Z*raw.p.extra I x := by
    change raw.Z*(1+raw.p.mass I)*((raw.p.F x+raw.p.extra I x)/(1+raw.p.mass I)) = _
    rw [mul_assoc,mul_div_cancel₀ _ (raw.p.norm_pos I).ne',mul_add]
  rw [law,law]
  change _ = (if covered c I i then 2*c.u i else c.u i)*(r-l)
  split
  · rename_i h
    rw [Axis.extra_eq,Axis.extra_eq,I.stable (h.1.trans (u.trans p)) (v.trans h.2),
      I.stable (h.1.trans u) (p.trans (v.trans h.2))]
    linear_combination 2*sub
  · rename_i h
    have e : raw.p.extra I l = raw.p.extra I r := by
      rcases a.noCross hi with z|z
      · have e := (b.noCross hi).resolve_right (fun y => h ⟨z,y⟩)
        simp [Axis.extra_eq,Interval.project,min_eq_left (e.trans u),
          min_eq_left (e.trans (u.trans p))]
      simp [Axis.extra,v.trans z,p.trans (v.trans z)]
    rw [e]
    linear_combination sub

theorem doubleValid (h : Valid c raw t w M) (a : c.knot I.l) (b : c.knot I.r)
    (room : t+1 ≤ w) : Valid (doubled c I) (raw.step I) (t+1) w M := by
  have powers (i : ℕ) (hi : i < m) : ∃ k : ℕ, k ≤ t+1 ∧ (doubled c I).u i = 2^k := by
    obtain ⟨k,hk,e⟩ := h.ht _ hi
    change ∃ k : ℕ, k ≤ t+1 ∧ (if covered c I i then 2*c.u i else c.u i) = 2^k
    split
    · exact ⟨k+1,by omega,by rw [e,pow_succ,mul_comm]⟩
    exact ⟨k,by omega,e⟩
  refine ⟨⟨h.width.edges,?_⟩,doubleRep h.affine a b,h.marks,powers⟩
  intro i hi
  obtain ⟨k,hk,e⟩ := powers i hi
  rw [e]
  refine shortInt (int2.pow _) ?_
  rw [abs_of_pos (by positivity)]
  exact Bits.grow (hk.trans room)

def bumpTest := both (le (r "left") (edge (r "j") (r "b")))
  (le (edge (r "j") (r "b"+1)) (r "right"))
def bumpWrite := put₂ "u" (r "j") (r "b") (2*ht (r "j") (r "b"))
def bumpCell := onlyIf bumpTest bumpWrite
def bumpLoop := times "b" (Online.m (r "j")) bumpCell
def bumpKeys := ["b","2/u"]

theorem bumpCondition (axis : num a "j" = j) (l : (num a "left":ℝ) = I.l)
    (rgt : (num a "right":ℝ) = I.r) (g : Reads a j c) (hi : i < m)
    (f : Keeps a v j bumpKeys) :
    val (v.set "b" i).mem bumpTest = 1 ↔ covered c I i := by
  let a₁ := num v "left" ≤ cell v "2/edge" ⌊num v "j"⌋₊ ⌊(i:ℚ)⌋₊
  let a₂ := cell v "2/edge" ⌊num v "j"⌋₊ ⌊(i:ℚ)+1⌋₊ ≤ num v "right"
  have h : a₁ ∧ a₂ ↔ covered c I i := by
    unfold a₁ a₂ covered
    rw [f.num "left" (by decide),f.num "j" (by decide),f.num "right" (by decide),
      axis,Nat.floor_natCast,Nat.floor_natCast,← Nat.cast_succ,Nat.floor_natCast,
      f.cell _ (by decide),f.cell _ (by decide),← Rat.cast_le (K:=ℝ),← Rat.cast_le (K:=ℝ),
      l,rgt,g.edge _ hi.le,g.edge _ hi]
  change (if (if a₁ then (1:ℚ) else 0) = 1 ∧ (if a₂ then (1:ℚ) else 0) = 1 then
    (1:ℚ) else 0) = 1 ↔ _
  simp [← h]

theorem doubleRun (axis : num a "j" = j) (l : (num a "left":ℝ) = I.l)
    (rgt : (num a "right":ℝ) = I.r) (g : Reads a j c)
    (wide : Width (doubled c I) w) (room : w ≤ p.W) (fuel : m ≤ p.K) :
    ∃ v, Runs p bumpLoop a v ∧ Keeps a v j bumpKeys ∧ Reads v j (doubled c I) := by
  let R (i : ℕ) (v : Point S) := Keeps a v j bumpKeys ∧
    ∀ k, k < m → (cell v "2/u" j k:ℝ) = if k < i then (doubled c I).u k else c.u k
  have start : R 0 a := ⟨Keeps.refl _,fun k h => by rw [if_neg (by omega),g.ht _ h]⟩
  have count : ⌊val a.mem (Online.m (r "j"))⌋₊ = m := by
    change ⌊cell a "1/m" ⌊num a "j"⌋₊ 0⌋₊ = _
    rw [axis,Nat.floor_natCast,g.len,Nat.floor_natCast]
  have body (i : ℕ) (hi : i < m) (v : Point S) (h : R i v) :
      ∃ u, Runs p bumpCell (v.set "b" i) u ∧ R (i+1) u := by
    have test := bumpCondition axis l rgt g hi h.1
    let z := v.set "b" i
    have frame : Keeps a z j bumpKeys := h.1.set (by decide) (by decide) _
    by_cases yes : covered c I i
    · let q := 2*cell v "2/u" j i
      let y := z.write ⟨"2/u",j,i,0⟩ q
      have value : (q:ℝ) = (doubled c I).u i := by
        unfold q
        rw [Rat.cast_mul,Rat.cast_ofNat,h.2 i hi,if_neg (by omega)]
        exact (if_pos yes).symm
      have small : bitsOK p.W q := fits (value.symm ▸ wide.heights _ hi) room
      have ix := (h.1.num "j" (by decide)).trans axis
      have run : Runs p bumpWrite z y := by
        refine Runs.put ?_ (Nat.floor_natCast _) rfl ?_ small
        · change ⌊num v "j"⌋₊ = _
          rw [ix,Nat.floor_natCast]
        change 2*cell v "2/u" ⌊num v "j"⌋₊ ⌊(i:ℚ)⌋₊ = _
        rw [ix,Nat.floor_natCast,Nat.floor_natCast]
      refine ⟨y,Walk.ifYes (test.mpr yes) run,frame.write (by decide) _ _,?_⟩
      intro k hk
      by_cases e : k = i
      · subst k;simp [y,afterWrite,value]
      simp [y,z,afterWrite,afterSet,e,h.2 _ hk,show k < i+1 ↔ k < i by omega]
    refine ⟨z,Walk.ifNo (test.not.mpr yes),frame,?_⟩
    intro k hk
    change (cell v "2/u" j k:ℝ) = _
    rw [h.2 k hk]
    by_cases e : k=i
    · subst k;simp [doubled,yes]
    simp only [show k < i+1 ↔ k < i by omega]
  obtain ⟨v,run,fr,d⟩ := iterate (R:=R) (s:="b") count fuel start body
  refine ⟨v,run,fr,⟨(fr.cell "1/m" (by decide) _ _).trans g.len,?_,?_⟩⟩
  · intro i hi;rw [fr.cell _ (by decide)];exact g.edge _ hi
  · intro i hi;rw [d i hi,if_pos hi]

end FixedPoint.Online.Proof.Slices
