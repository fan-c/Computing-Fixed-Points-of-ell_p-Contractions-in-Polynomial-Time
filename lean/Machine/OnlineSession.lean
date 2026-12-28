import Machine.OnlineCycle

namespace FixedPoint.Online

structure Input where
  d : ℕ
  p : ℚ
  eps : ℚ
  snap : Bool

def Input.inRange (x : Input) (K W : ℕ) :=
  x.d ≤ K ∧ bitsOK W x.p ∧ bitsOK W x.eps

def start (K : ℕ) (a : C) (x : Input) := boot K a x.d x.p x.eps x.snap

def resume (K W : ℕ) (a : C) (s : State) : Meter :=
  cycle K W (width K W (price K a)) (price K a+1) s

/-- A run through any number of exchanges. All four indices are
measurements from the executing controller, including the generated
arithmetic code. No hypothesis on the legality of packet contents. -/
inductive Session (K W : ℕ) (a : C) (x : Input) :
    State → ℕ → ℕ → ℕ → ℕ → Prop
  | beginAt : Session K W a x (start K a x) 0 0 0 0
  | receive {s t u r q asks ticks ops probes}
      (prev : Session K W a x s asks ticks ops probes)
      (sent : (resume K W a s).event = .ask q t)
      (back : respond K W t r = some u) :
      Session K W a x u (asks+1) (ticks+(resume K W a s).ticks)
        (ops+(resume K W a s).ops) (probes+(resume K W a s).probes)

variable {K W v i j k n : ℕ} {a : C} {x : Input} {s : State}

theorem resume_ok (h : History K W (start K a x) s n v) (st : Stable K W s) :
    let z := resume K W a s
    z.event = (seek K W s).1 ∧ Continues K W z.event ∧
    Billed z (seek K W s).2 (roomCap K (price K a)) := by
  have l := ledger h
  change n + due K s.todo ≤ price K a + 0 ∧ v ≤ n ∧ s.mem.heap.length ≤ 5+n at l
  exact cycle_ok st (by omega) (by unfold roomCap;omega) (by omega)

theorem refines (d : x.inRange K W) (h : Session K W a x s v i j k) :
    ∃ n, History K W (start K a x) s n v ∧ Stable K W s ∧
      i ≤ n ∧ j ≤ n ∧ k ≤ n*roomCap K (price K a) := by
  induction h with
  | beginAt =>
    exact ⟨0,.beginAt,boot_ok a x.snap d.1 d.2.1 d.2.2,le_rfl,le_rfl,Nat.zero_le _⟩
  | @receive s t u r q asks ticks ops probes prev sent back ih =>
    obtain ⟨cost,y,p,e,f,g⟩ := ih
    obtain ⟨eq,b,l,w,z⟩ := resume_ok y p
    rw [sent,Continues] at b
    refine ⟨_,.receive y (eq.symm.trans sent) back,supplied b back,
      Nat.add_le_add e l,Nat.add_le_add f w,?_⟩
    rw [add_mul]
    exact Nat.add_le_add g z

/-- The prefix theorem includes the next event. The available resource
decreases at each nonterminal exchange even on malformed service data. -/
theorem uniform (d : x.inRange K W) (h : Session K W a x s v i j k) :
    let z := resume K W a s
    let A := (poly a).eval K
    z.event = (seek K W s).1 ∧ Continues K W z.event ∧
    Ready K (5+A) A z.event ∧ v ≤ A ∧ i+z.ticks ≤ A ∧ j+z.ops ≤ A ∧
    k+z.probes ≤ A * roomCap K A ∧
    (image (width K W A) s.mem).length ≤ roomCap K A * TM.span (width K W A) := by
  obtain ⟨cost,y,p,e,f,g⟩ := refines d h
  obtain ⟨eq,b,l,w,z⟩ := resume_ok y p
  obtain ⟨u,t,mem,r⟩ := online y
  dsimp only
  rw [polynomial] at u ⊢
  have g' : cost+(seek K W s).2 ≤ price K a := by omega
  refine ⟨eq,b,?_,by omega,by omega,by omega,?_,?_⟩
  · rw [eq]
    generalize (seek K W s).1 = o at r ⊢
    cases o <;> simp only [Ready] at r ⊢ <;> first | exact r | omega
  · apply le_trans (Nat.add_le_add g z)
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ g'
  · rw [image_length]
    have := p.limit
    exact Nat.mul_le_mul_right _ (by unfold roomCap;omega)

end FixedPoint.Online
