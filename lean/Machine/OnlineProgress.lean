import Machine.OnlineResults

/-! Exact outstanding simulation interface. Each premise is local to
one source instruction. There is no postcondition on a completed run,
no query budget premise and no assumed fixed point. -/
namespace FixedPoint.Online

variable {S : Type} {K W : ℕ} {x : Input} {u : Cursor} {b : S}

def Enabled (K W : ℕ) (x : Input) (u : Cursor) : Prop :=
  let m := u.current.mem
  match u.current.todo with
  | [] => False
  | .exec (.put _ _ _ _ e) :: _ => bitsOK W (val m e)
  | .exec (.guard e) :: _ => val m e = 1
  | .exec (.loop _ e _ _) :: _ | .exec (.call _ e) :: _ => ⌊val m e⌋₊ ≤ K
  | .exec (.finish e) :: _ =>
      ⌊val m e⌋₊ ≤ K ∧ audit x u.past (data m ⌊val m e⌋₊)
  | _ => True

structure Simulation (K W : ℕ) (x : Input) (o : Service S) (b : S) where
  inv : Cursor → S → Prop
  initialOK : inv (initial K x) b
  ready : ∀ {u s}, inv u s → Enabled K W x u
  internal : ∀ {u s t}, inv u s → step K W u.current = .next t → inv ⟨t,u.past⟩ s
  external : ∀ {u s q t}, inv u s → step K W u.current = .ask q t →
    ∃ v, replyTo K W u q t (o s q).1 = some v ∧ inv v (o s q).2

def Live (x : Input) (l : List Check.Exchange) : Event → Prop
  | .error => False
  | .result y => audit x l y
  | _ => True

theorem live_step (h : Enabled K W x u) : Live x u.past (step K W u.current) := by
  rcases u with ⟨⟨_|⟨f,fs⟩,m⟩,l⟩
  · contradiction
  cases f with
  | exec c =>
    cases c <;> simp only [Enabled] at h <;> simp only [step,dispatch,Live]
    all_goals (try split) <;> simp_all
  | iter a i n g y =>
    cases n <;> simp only [step,dispatch] <;> (try split) <;> trivial

variable {o : Service S} {seed : S} (z : Simulation K W x o seed)

def Advances (b : S) (u : Cursor) : Status → Prop
  | .request q t => ∃ v, replyTo K W u q t (o b q).1 = some v ∧ z.inv v (o b q).2
  | .answer _ => True
  | .stopped => False

theorem turn (v : z.inv u b) : Advances z b u (interact K W x u) := by
  rcases u with ⟨s,l⟩
  unfold interact
  change Advances z b ⟨s,l⟩ (expose x ⟨s,l⟩ (seek K W s).1)
  induction s using seek.induct K W with
  | case1 s t e ih =>
    rw [seek,e]
    exact ih (z.internal v e)
  | case2 s g =>
    have a := live_step (z.ready v)
    change Live x l (step K W s) at a
    rw [seek]
    cases e : step K W s with
    | next t => exact False.elim (g t e)
    | error => rw [e,Live] at a;contradiction
    | result y =>
      rw [e,Live] at a
      simp only [expose,a,↓reduceIte,Advances]
    | ask q t => exact z.external v e

theorem progress (n : ℕ) (v : z.inv u b) :
    (drive K W x o n u b).2 ≠ .stopped := by
  induction n generalizing u b with
  | zero => simp [drive]
  | succ n ih =>
    have g := turn z v
    rw [drive]
    cases e : interact K W x u with
    | stopped => rw [e,Advances] at g;contradiction
    | answer y => simp
    | request q t =>
      rw [e,Advances] at g
      obtain ⟨w,p,a⟩ := g
      dsimp only
      rw [p]
      exact ih a

/-- This sufficiency theorem does not supply Simulation. -/
theorem reaches {k : ℕ} {F : (Fin x.d → ℝ) → Fin x.d → ℝ}
    (h : Honest x.d F o) (sim : Simulation (ceiling x k) (ceiling x k) x o seed) :
    ∃ y, (run x k o seed).2 = .answer y := by
  have a := progress sim (price (ceiling x k) solver+1) sim.initialOK
  change (run x k o seed).2 ≠ .stopped at a
  have g := (running (x:=x) h k seed).2.1.1
  change (run x k o seed).2 ≠ .fuel at g
  cases e : (run x k o seed).2 with
  | answer y => exact ⟨y,rfl⟩
  | stopped => contradiction
  | fuel => contradiction

end FixedPoint.Online
