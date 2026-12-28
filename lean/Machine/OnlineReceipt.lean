import Machine.OnlineHeaders

namespace FixedPoint.Online.Check
open One.Paper
variable {d : ℕ} {x y : List ℚ}

def part (l : List ℚ) (j : ℕ) := l[j]?.getD 0

noncomputable def vector (d : ℕ) (l : List ℚ) (j : Fin d) : ℝ :=
  part l j.val

def inside (d : ℕ) (l : List ℚ) : Bool :=
  decide (l.length = d ∧ ∀ j : Fin d, 0 ≤ part l j ∧ part l j ≤ 1)

theorem checked (h : inside d x) : x.length = d ∧ InCube (vector d x) := by
  obtain ⟨u,g⟩ := of_decide_eq_true h
  exact ⟨u,fun j => by rw [Set.mem_Icc,vector];exact_mod_cast g j⟩

def copy (b : ℕ) (c : Bool) (l : List ℚ) :=
  if c then l.map (nearest b) else l

theorem copy_eq (b : ℕ) (c : Bool) (h : x.length = d) :
    vector d (copy b c x) = if c then snap b (vector d x) else vector d x := by
  cases c with
  | false => rfl
  | true =>
    funext i
    have v : i.val < x.length := h.symm ▸ i.isLt
    simp [vector,part,copy,snap,List.getElem?_eq_getElem v,nearest_cast]

abbrev Exchange := Request × List ℚ

/-- Contract on an actual map request only. It does not assert that the
point is a solution or even that the source ever returns it. -/
def Legit (F : (Fin d → ℝ) → Fin d → ℝ) (r : Exchange) :=
  ∀ (b : ℕ) (l : List ℚ), r.1 = ⟨.map,(b:ℚ)::l⟩ → l.length = d →
    InCube (vector d l) → vector d r.2 = snap b (F (vector d l))

def matchesAt (b d : ℕ) (c : Bool) (x : List ℚ) (r : Exchange) : Bool :=
  match r.1.port with
  | .map => decide (r.1.data = (b:ℚ)::copy b c x ∧ r.2.length = d)
  | _ => false

theorem response {F : (Fin d → ℝ) → Fin d → ℝ} {r : Exchange} {b : ℕ} {c : Bool}
    (v : Legit F r) (p : inside d x) (t : matchesAt b d c x r) :
    vector d r.2 = snap b (F (if c then snap b (vector d x) else vector d x)) := by
  obtain ⟨l,a⟩ := checked p
  have e : r.1 = ⟨.map,(b:ℚ)::copy b c x⟩ := by
    rcases r with ⟨⟨p,g⟩,r⟩
    cases p <;> simp [matchesAt] at t
    simp [t.1]
  rw [← copy_eq b c l]
  apply v _ _ e
  · cases c <;> simp [copy,l]
  · rw [copy_eq b c l]
    split
    · exact snap_cube a b
    · exact a

def signedTest (d : ℕ) (e : ℚ) (x y : List ℚ) :=
  decide ((∑ j : Fin d, |(1-e/(4*d))*part y j-part x j|) ≤
    e/2 + 2*(d:ℚ)*(1/2)^oneB d e)

def score (p : ℚ) (m : ℕ) (z : ℚ) := z*pw (p-1) m z

def factor (p : ℚ) : ℚ := if p-1 = (⌊p-1⌋₊:ℚ) then 1 else 3/4

def finiteTest (d : ℕ) (p e : ℚ) (x y : List ℚ) :=
  let m := manyM d p e
  decide ((∑ j : Fin d, score p m |(1-e/(8*d))*part y j-part x j|) ≤
    factor p * score p m (e/2))

def one (d : ℕ) (e : ℚ) (c : Bool) (x : List ℚ) (r : Exchange) : Bool :=
  inside d x && matchesAt (oneB d e) d c x r && signedTest d e x r.2

def many (d : ℕ) (p e : ℚ) (c : Bool) (x : List ℚ) (r : Exchange) : Bool :=
  inside d x && matchesAt (manyB d p e) d c x r && finiteTest d p e x r.2

end FixedPoint.Online.Check
