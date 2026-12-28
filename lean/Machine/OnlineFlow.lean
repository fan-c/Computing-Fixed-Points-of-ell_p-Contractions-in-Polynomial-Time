import Machine.OnlineFuel

namespace FixedPoint.Online
variable {K W : ℕ} {s t : State}

/-- The controller runs up to the first external event. Its input has no
service parameter. The decreasing measure is erased from execution. -/
def seek (K W : ℕ) (s : State) : Event × ℕ :=
  match _e : step K W s with
  | .next t =>
    let z := seek K W t
    (z.1,fee K s + z.2)
  | v => (v,fee K s)
termination_by due K s.todo
decreasing_by
  have p := spend K W s
  rw [_e,left] at p
  have := active _e
  omega

def room : Event → ℕ
  | .ask _ s | .next s => s.mem.heap.length
  | _ => 0

theorem askHeap {q : Request} (e : step K W s = .ask q t) :
    t.mem.heap.length = s.mem.heap.length ∧ 1 ≤ fee K s ∧ q.data.length ≤ K := by
  rcases s with ⟨_|⟨⟨a⟩|⟨a,i,n,g,b⟩,fs⟩,m⟩
  · contradiction
  · cases a <;> simp only [step,dispatch] at e <;> (try split at e) <;>
      first | contradiction | (cases e; simp [fee,bill,price,data];omega)
  · cases n <;> simp only [step,dispatch] at e <;> (try split at e) <;> contradiction

def Ready (K : ℕ) (m paid : ℕ) : Event → Prop
  | .next _ => False
  | .ask p t => t.mem.heap.length ≤ m+paid ∧ 1 ≤ paid ∧ p.data.length ≤ K
  | .result x => x.length ≤ K
  | .error => True

theorem finalLen {x} (e : step K W s = .result x) : x.length ≤ K := by
  rcases s with ⟨_|⟨⟨a⟩|⟨a,i,n,g,b⟩,fs⟩,m⟩
  · contradiction
  · cases a <;> simp only [step,dispatch] at e <;> (try split at e) <;>
      first | contradiction | (cases e; simp [data];omega)
  · cases n <;> simp only [step,dispatch] at e <;> (try split at e) <;> contradiction

theorem seek_ok (K W : ℕ) (s : State) :
    (seek K W s).2 + left K (seek K W s).1 ≤ due K s.todo ∧
    Ready K s.mem.heap.length (seek K W s).2 (seek K W s).1 := by
  induction s using seek.induct K W with
  | case1 s t e ih =>
    have p := spend K W s
    rw [e,left] at p
    have := active e
    have := heap_growth e
    rw [seek,e]
    simp only
    refine ⟨by omega,?_⟩
    obtain ⟨_,h⟩ := ih
    generalize (seek K W t).1 = v at h ⊢
    cases v <;> simp only [Ready] at h ⊢ <;> first | exact h | omega
  | case2 s h =>
    generalize e : step K W s = v
    have p := spend K W s
    rw [e] at p
    rw [seek,e]
    cases v with
    | next t => exact False.elim (h t e)
    | ask q t => exact ⟨p,by simpa [Ready,(askHeap e).1] using (askHeap e).2⟩
    | result x => exact ⟨p,finalLen e⟩
    | error => exact ⟨p,trivial⟩

/-- A chronological interaction. The next continuation accepts just
one reply. There is no oracle predicting a later branch. -/
inductive History (K W : ℕ) (s : State) : State → ℕ → ℕ → Prop
  | beginAt : History K W s s 0 0
  | receive {u t next cost asks q reply}
      (prev : History K W s u cost asks)
      (issued : (seek K W u).1 = .ask q t)
      (back : respond K W t reply = some next) :
      History K W s next (cost+(seek K W u).2) (asks+1)

theorem ledger {n v : ℕ} (a : History K W s t n v) :
    n + due K t.todo ≤ due K s.todo ∧ v ≤ n ∧
      t.mem.heap.length ≤ s.mem.heap.length + n := by
  induction a with
  | beginAt => simp
  | @receive u t z cost asks q reply prev issued back ih =>
    obtain ⟨c,g⟩ := seek_ok K W u
    rw [issued,left] at c
    rw [issued,Ready] at g
    unfold respond at back
    split at back
    · cases back;dsimp;omega
    · contradiction

theorem online {n v : ℕ} {a : C} {d : ℕ} {p eps : ℚ} {snap : Bool}
    (e : History K W (boot K a d p eps snap) t n v) :
    let z := seek K W t
    n + z.2 + left K z.1 ≤ (poly a).eval K ∧ v ≤ n ∧
    t.mem.heap.length ≤ 5+n ∧ Ready K (5+n) z.2 z.1 := by
  have l := ledger e
  change n + due K t.todo ≤ price K a + 0 ∧ v ≤ n ∧ t.mem.heap.length ≤ 5+n at l
  obtain ⟨g,h⟩ := seek_ok K W t
  dsimp only
  rw [polynomial]
  refine ⟨by omega,l.2.1,l.2.2,?_⟩
  generalize (seek K W t).1 = r at h ⊢
  cases r <;> simp only [Ready] at h ⊢ <;> first | exact h | omega

end FixedPoint.Online
