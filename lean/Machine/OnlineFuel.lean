import Machine.OnlineCore

namespace FixedPoint.Online

/-- Maximum dispatch and scalar work. The two children of a conditional
are both budgeted, while every loop accounts for the test and counter. -/
def price (K : ℕ) : C → ℕ
  | .skip => 1
  | .seq a b => 1 + price K a + price K b
  | .cond t a b => nodes t + 1 + price K a + price K b
  | .put _ i j k v => nodes i + nodes j + nodes k + nodes v + 6
  | .guard e => nodes e + 1
  | .loop _ n g b => nodes n + 3 + K*(nodes g + 2 + price K b)
  | .call _ n => nodes n + 4*K + 5
  | .finish n => nodes n + K + 2

def weight (K : ℕ) : Frame → ℕ
  | .exec a => price K a
  | .iter _ _ n g b => 1+n*(nodes g + 2 + price K b)

def bill (K : ℕ) : Frame → ℕ
  | .exec (.seq _ _) => 1
  | .exec (.cond t _ _) => nodes t + 1
  | .exec (.loop _ n _ _) => nodes n + 2
  | .exec a => price K a
  | .iter _ _ 0 _ _ => 1
  | .iter _ _ (_+1) g _ => nodes g + 2

def due (K : ℕ) (fs : List Frame) := (fs.map (weight K)).sum
def left (K : ℕ) : Event → ℕ
  | .next s | .ask _ s => due K s.todo
  | _ => 0

@[simp] theorem due_cons (K f fs) : due K (f::fs) = weight K f + due K fs := by
  simp [due]

theorem bill_pos (K : ℕ) (a : Frame) : 0 < bill K a := by
  cases a with
  | exec c => cases c <;> simp [bill,price]
  | iter _ _ n => cases n <;> simp [bill]

theorem amortized (K W : ℕ) (m : Mem) (fs : List Frame) (f : Frame) :
    bill K f + left K (dispatch K W m fs f) ≤ due K (f::fs) := by
  cases f with
  | exec c =>
    cases c with
    | loop a n g b =>
      simp only [bill,dispatch,due_cons,weight,price]
      split
      · rename_i h
        have v := Nat.mul_le_mul_right (nodes g + 2 + price K b) h
        simp only [left,due_cons,weight];omega
      · simp [left];omega
    | cond =>
      simp only [bill,dispatch,left,due_cons,weight,price]
      split <;> omega
    | _ =>
      simp only [bill,dispatch,due_cons,weight,price]
      try split
      all_goals simp [left,weight,add_assoc]
  | iter a i n g b =>
    cases n with
    | zero => simp [dispatch,bill,left,weight]
    | succ n =>
      simp only [bill,dispatch,due_cons,weight,Nat.succ_mul]
      split <;> simp only [left,due_cons,weight] <;> omega

theorem heap_growth {K W : ℕ} {s t : State} (h : step K W s = .next t) :
    t.mem.heap.length ≤ s.mem.heap.length + 1 := by
  rcases s with ⟨_|⟨⟨a⟩|⟨a,i,n,g,b⟩,fs⟩,m⟩
  · contradiction
  · cases a <;> simp only [step,dispatch] at h <;> (try split at h) <;>
      first | contradiction | (cases h;simp [push])
  · cases n <;> simp only [step,dispatch] at h <;> (try split at h) <;>
      cases h <;> simp [push]

def fee (K : ℕ) (s : State) :=
  match s.todo with
  | [] => 0
  | f::_ => bill K f

theorem spend (K W : ℕ) (s : State) :
    fee K s + left K (step K W s) ≤ due K s.todo := by
  rcases s with ⟨_|⟨f,fs⟩,m⟩
  · exact le_rfl
  · exact amortized K W m fs f

theorem active {K W : ℕ} {s t : State} (h : step K W s = .next t) :
    0 < fee K s := by
  rcases s with ⟨_|⟨f,fs⟩,m⟩
  · contradiction
  · exact bill_pos K f

noncomputable def poly : C → Polynomial ℕ
  | .skip => 1
  | .seq a b => 1 + poly a + poly b
  | .cond t a b => Polynomial.C (nodes t + 1) + poly a + poly b
  | .loop _ n g b => Polynomial.C (nodes n + 3) +
      Polynomial.X * (Polynomial.C (nodes g + 2) + poly b)
  | .call _ n => Polynomial.C (nodes n) + Polynomial.C 4*Polynomial.X + Polynomial.C 5
  | .finish n => Polynomial.C (nodes n) + Polynomial.X + Polynomial.C 2
  | .put a i j k v => Polynomial.C (price 0 (.put a i j k v))
  | .guard t => Polynomial.C (nodes t+1)

theorem polynomial (c : C) (K : ℕ) : (poly c).eval K = price K c := by
  induction c <;> simp [poly,price, *]

end FixedPoint.Online
