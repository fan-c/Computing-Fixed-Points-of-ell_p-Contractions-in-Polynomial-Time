import Machine.SimBandScan

noncomputable section
namespace FixedPoint.Online.Proof.Selection
open Cells Draft
variable {S : Type} {p : Env S} {a b u : Point S} {n d base w : ℕ} {θ : ℝ}
  {names : List String}

theorem Same.write (h : Same a b names) {s : String} (ok : s ∈ names) (i j : ℕ) (q : ℚ) :
    Same a (b.write ⟨s,i,j,0⟩ q) names := by
  refine ⟨h.state,h.past,h.reply,?_⟩
  intro t e k l m
  have ne : t ≠ s := by rintro rfl;contradiction
  simp [Point.write,push,fetch,beq_key,ne,h.heap t e]

theorem Same.more (h : Same a b names) {ys : List String}
    (sub : ∀ t ∈ names, t ∈ ys) : Same a b ys :=
  ⟨h.state,h.past,h.reply,fun t e => h.heap _ (fun x => e (sub t x))⟩

def values (a : Point S) (i : ℕ) := cell a "1/vertex" i 0
def tmp := ["t","1/vertex","term"]
def blank := put "vertex" (r "t") 0
def fill := times "t" (r "S") blank

theorem fill_all (len : num a "S" = n) (room : n ≤ p.K) :
    ∃ v, Runs p fill a v ∧ Same a v tmp ∧ num v "term" = num a "term" ∧
      ∀ i < n, values v i = 0 := by
  let R (m : ℕ) (u : Point S) :=
    Same a u tmp ∧ num u "term" = num a "term" ∧ ∀ i < m, values u i = 0
  have count : ⌊val a.mem (r "S")⌋₊ = n := by rw [reg,len,Nat.floor_natCast]
  apply iterate (p:=p) (R:=R) count room ⟨.refl _,rfl,by simp⟩
  rintro i _ u ⟨fr,tm,earlier⟩
  let v := u.set "t" i
  have k : ⌊val v.mem (r "t")⌋₊ = i := Nat.floor_natCast _
  refine ⟨v.write ⟨"1/vertex",i,0,0⟩ 0,.put k rfl rfl rfl (fit_zero _),
     (fr.set (s:="t") (by decide) _).write (by decide) _ _ _,tm,?_⟩
  intro j hj
  unfold values v
  rw [afterWrite]
  split
  · rfl
  · rename_i h
    rw [afterSet,if_neg (by simp)]
    exact earlier j (by simp at h;omega)

def addMass := put "vertex" (r "base"+r "t") (r "term"*(1-r "theta"))
def nextTerm := set "term" (r "term"*r "theta")
def update := block [addMass,nextTerm]
def sweep := times "t" (r "degree") update
def lastMass := put "vertex" (r "base"+r "degree") (r "term")

structure Progress (a : Point S) (base n : ℕ) (θ : ℝ) (i : ℕ) (u : Point S) : Prop where
  same : Same a u tmp
  term : (num u "term" : ℝ) = θ^i
  entry : ∀ j, j < n → (values u j:ℝ) =
    if base ≤ j ∧ j < base+i then Draft.mass θ (j-base) else 0

def termWidth (w d : ℕ) := w*d+(0+w+1)

theorem advance {i : ℕ} (start : num a "base" = base) (angle : (num a "theta" : ℝ) = θ)
    (short : Bits.Short w θ) (width : termWidth w d ≤ p.W)
    (hi : i < d) (h : Progress a base n θ i u) :
    ∃ v, Runs p update (u.set "t" i) v ∧ Progress a base n θ (i+1) v := by
  let z := u.set "t" i
  let y := num u "term"*(1-num u "theta")
  let q := num u "term" * num u "theta"
  let b := z.write ⟨"1/vertex",base+i,0,0⟩ y
  have eq : (num u "theta":ℝ) = θ := by rw [h.same.num _ (by decide),angle]
  have addr : ⌊val z.mem (r "base"+r "t")⌋₊ = base+i := by
    change ⌊num u "base"+i⌋₊ = _
    rw [h.same.num _ (by decide),start,← Nat.cast_add,Nat.floor_natCast]
  have value : (y:ℝ) = Draft.mass θ i := by
    unfold y Draft.mass
    rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,h.term,eq,pow_succ];ring
  have write : Runs p addMass z b := by
    refine Runs.put addr rfl rfl (q:=y) rfl (fits ?_ width)
    unfold y
    rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,h.term,eq]
    exact ((short.pow i).up (Nat.mul_le_mul_left _ hi.le)).mul (Bits.one.sub short)
  have incEq : (q:ℝ) = θ^(i+1) := by unfold q;rw [Rat.cast_mul,h.term,eq,pow_succ]
  have incRun : Runs p nextTerm b (b.set "term" q) := by
    refine Runs.set rfl (fits ?_ width)
    rw [incEq]
    exact (short.pow _).up ((Nat.mul_le_mul_left w hi).trans (Nat.le_add_right _ _))
  refine ⟨_,.cons write (.cons incRun .skip),⟨?_,incEq,?_⟩⟩
  · exact ((h.same.set (s:="t") (by decide) _).write (s:="1/vertex") (by decide) _ _ _).set (by decide) _
  intro j hj
  unfold values b z
  rw [afterSet,if_neg (by simp),afterWrite]
  by_cases same : j = base+i
  · subst j
    rw [if_pos (by simp),value,if_pos (by omega),Nat.add_sub_cancel_left]
  rw [if_neg (by simp [same]),afterSet,if_neg (by simp)]
  have entry := h.entry j hj
  unfold values at entry
  rw [entry]
  split_ifs <;> first | rfl | omega

end FixedPoint.Online.Proof.Selection
