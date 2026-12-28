import Machine.NumRefine

noncomputable section
namespace FixedPoint.Online.Proof.Slices
open One.Paper Bits.Signed Bits Cells Selection
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {c : Curve m} {x : ℝ}

def axisNames := ["1/m","2/u","2/edge","1/Z"]

def Keeps (a v : Point S) (j : ℕ) (names : List String) :=
  ∀ s i l, s ∉ names ∨ (s ∈ axisNames ∧ i ≠ j) → cell v s i l = cell a s i l

variable {names : List String}
theorem Keeps.refl (a : Point S) : Keeps a a j names := fun _ _ _ _ => rfl

theorem Keeps.trans (f : Keeps a v j names) (g : Keeps v u j names) : Keeps a u j names :=
  fun _ _ _ h => (g _ _ _ h).trans (f _ _ _ h)

theorem Keeps.more {d : List String} (f : Keeps a v j names)
    (ok : ∀ s ∈ names, s ∈ d) : Keeps a v j d := by
  intro s i l e
  exact f _ _ _ (e.imp (fun h g => h (ok s g)) id)

theorem Keeps.fromSame (f : Same a v names) (ok : ∀ s ∈ axisNames, s ∉ names) :
    Keeps a v j names := fun s _ _ e => f.cell s (e.elim id (fun h => ok _ h.1)) _ _

theorem Keeps.set (f : Keeps a v j names) {s : String} (ok : s ∈ names)
    (temp : s ∉ axisNames) (q : ℚ) : Keeps a (v.set s q) j names := by
  intro t i l h
  have ne : t ≠ s := by rintro rfl;tauto
  rw [afterSet,if_neg (by tauto)]
  exact f _ _ _ h

theorem Keeps.write (f : Keeps a v j names) {s : String} (ok : s ∈ names)
    (k : ℕ) (q : ℚ) : Keeps a (v.write ⟨s,j,k,0⟩ q) j names := by
  intro t i l h
  rw [afterWrite,if_neg (by rintro ⟨rfl,rfl,rfl⟩;tauto)]
  exact f _ _ _ h

theorem Keeps.cell (f : Keeps a v j names) (s : String) (ok : s ∉ names) (i l : ℕ) :
    Cells.cell v s i l = Cells.cell a s i l := f s i l (.inl ok)

theorem Keeps.num (f : Keeps a v j names) (s : String) (ok : s ∉ names) :
    Cells.num v s = Cells.num a s := f s 0 0 (.inl ok)

theorem Reads.frame (g : Reads a j c) (f : Same a v names)
    (ok : ∀ s ∈ axisNames, s ∉ names) : Reads v j c := by
  have h := Keeps.fromSame (j:=j) f ok
  refine ⟨(h.cell _ (ok "1/m" (by decide)) _ _).trans g.len,?_,?_⟩
  · intro i hi;rw [h.cell _ (ok "2/edge" (by decide)),g.edge _ hi]
  · intro i hi;rw [h.cell _ (ok "2/u" (by decide)),g.ht _ hi]

def seekKeys := ["ja","cut","pos","scan"]
def scanTest := lt (edge (r "ja") (r "pos")) (r "cut")
def jump := inc "pos" 1
def seekStart (axis value : E) : List C := [
  set "ja" axis,set "cut" value,set "pos" 0,.loop "scan" count scanTest jump]

structure Located (a : Point S) (j k : ℕ) (x : ℝ) (v : Point S) : Prop where
  frame : Same a v seekKeys
  axis : num v "ja" = j
  pos : num v "pos" = k
  cut : (num v "cut":ℝ) = x

theorem scanKnot (g : Reads a j c) (width : m ≤ p.W) (target : k ≤ m)
    (eq : x ≤ c.e k) (before : ∀ l, l < k → c.e l < x)
    (n : ℕ) (rem : i+n=m) (hi : i ≤ k) (state : Located a j i x v) :
    ∃ y, (∀ t, Path p (.iter "scan" i n scanTest jump::t) v t y) ∧ Located a j k x y := by
  induction n generalizing i v with
  | zero =>
    have done : i = k := by omega
    subst i
    exact ⟨v,fun _ => .internal rfl rfl rfl .refl,state⟩
  | succ n ih =>
    have test : val (push v.mem ⟨"scan",0,0,0⟩ i) scanTest = 1 ↔ c.e i < x := by
      change (if cell v "2/edge" ⌊num v "ja"⌋₊ ⌊num v "pos"⌋₊ < num v "cut" then
        (1:ℚ) else 0) = 1 ↔ _
      rw [state.axis,state.pos,Nat.floor_natCast,Nat.floor_natCast,state.frame.cell _ (by decide),
        ← g.edge _ (hi.trans target),← state.cut,Rat.cast_lt]
      simp
    rcases hi.lt_or_eq with h|rfl
    · let z := v.set "scan" i
      let y := z.set "pos" (i+1:ℕ)
      have go : Runs p jump z y := by
        refine Runs.set ?_ (fit_nat (p:=p) (n:=i+1) (by omega))
        change num v "pos" + 1 = _
        rw [state.pos,Nat.cast_succ]
      have next : Located a j (i+1) x y :=
        ⟨(state.frame.set (s:="scan") (by decide) _).set (by decide) _,state.axis,rfl,state.cut⟩
      obtain ⟨o,path,f⟩ := ih (i:=i+1) (by omega) h next
      have t := test.mpr (before i h)
      exact ⟨o,fun tail => .internal (b:=z)
        (by simp [Point.cursor,step,dispatch,t,z,Point.set,Point.write]) rfl rfl
        ((go _).join (path tail)),f⟩
    have t := test.not.mpr eq.not_gt
    exact ⟨v,fun _ => .internal (by simp [Point.cursor,step,dispatch,t]) rfl rfl .refl,state⟩

theorem seekKnot {axis value : E} (g : Reads a j c) (fuel : m ≤ p.K) (width : m ≤ p.W)
    (axisEq : val a.mem axis = j) (roomJ : j ≤ p.W)
    (cut : (val (a.set "ja" j).mem value:ℝ) = x) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (small : Short p.W x) :
    ∃ k v, Front p (seekStart axis value) a v ∧ Located a j k x v ∧
      k ≤ m ∧ x ≤ c.e k ∧ ∀ l, l < k → c.e l < x := by
  obtain ⟨k,hk,e,before⟩ := c.hit hx
  let q := val (a.set "ja" j).mem value
  let z := ((a.set "ja" j).set "cut" q).set "pos" 0
  have init : Located a j 0 x z :=
    ⟨(((Same.refl a).set (s:="ja") (by decide) _).set (s:="cut")
      (by decide) _).set (by decide) _,rfl,rfl,cut⟩
  obtain ⟨v,go,state⟩ := scanKnot g width hk e before m (by simp) (Nat.zero_le _) init
  have len : ⌊val z.mem count⌋₊ = m := by
    change ⌊cell a "1/m" ⌊(j:ℚ)⌋₊ 0⌋₊ = _
    rw [Nat.floor_natCast,g.len,Nat.floor_natCast]
  have run : Runs p (.loop "scan" count scanTest jump) z v :=
    fun t => .internal (by simp [Point.cursor,step,dispatch,len,fuel]) rfl rfl (go t)
  have ok : bitsOK p.W q := fits (cut.symm ▸ small) le_rfl
  exact ⟨k,v,.cons (.set axisEq (fit_nat (p:=p) roomJ)) (.cons (.set rfl ok)
    (.cons (.set rfl (fit_zero _)) (.cons run .nil))),state,hk,e,before⟩

end FixedPoint.Online.Proof.Slices
