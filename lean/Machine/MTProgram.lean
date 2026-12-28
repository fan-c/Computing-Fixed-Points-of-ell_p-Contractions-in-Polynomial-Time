import Machine.MTJourney

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}

variable {r y : List ℚ}

variable {k e n : ℕ} {S : Type} {o : Service S} {b : S} {u : Cursor}


/-- Execute the entire controller on a single input word and three
blank scratch tapes. All observed words are generated during execution. -/
theorem Device.execute (D : Device k)
    (sim : Simulation (ceiling x k) (ceiling x k) x o b) :
    let z := run x k o b
    ∃ y, z.2 = .answer y ∧ Served o b (chronology z.1.past) ∧
      Exec D.program (fresh (code x)) (fresh (code y)) (chronology z.1.past)
        (cost (arena (ceiling x k)) D.a D.d) := by
  let K := ceiling x k
  let z := run x k o b
  have h := room_start x k
  obtain ⟨y,l,e,a,p,m⟩ := D.journey sim sim.initialOK h
    (show due K (initial K x).current.todo < price K solver+1 from Nat.lt_succ_of_le h.dueLe)
  change chronology z.1.past = l at a
  subst l
  refine ⟨y,e,p,?_⟩
  have d : Go pop (finalTape y) (fresh (code y)) 2 := .act
  have q := Exec.seq (D.boot x) (Exec.seq m d)
  rw [List.append_nil,List.nil_append] at q
  apply q.up
  have t := Nat.pow_le_pow_left (Nat.add_le_add_right (input_le x k) 2) D.a
  have g : due K (initial K x).current.todo * turnCost (arena K) D.d ≤ arena K * turnCost (arena K) D.d :=
    Nat.mul_le_mul_right _ (h.dueLe.trans (price_le K))
  unfold cost
  dsimp only [K] at *
  omega

theorem buffer_low {I : Type} {a f : I → ℕ} (h : Low a f) : Low a (fun i => buffer (f i)) := by
  have v := (((Low.const a static).add ((Low.const _ 100).mul h)).add (.const _ 120))
  have w := (((v.add (.const _ 1)).mul (h.add (.const _ 5))).add (.const _ 1))
  exact (((Low.const _ 4).mul w).add ((Low.const _ 16).mul h)).add (.const _ 64)

theorem cost_low {I : Type} {s f : I → ℕ} (h : Low s f) (a d : ℕ) :
    Low s (fun i => cost (f i) a d) := by
  have B := buffer_low h
  have T := ((((B.add (.const _ 2)).pow d).add ((Low.const _ 16).mul B)).add (.const _ 32))
  exact (((((Low.const _ 8).mul h).add (.const _ 2)).pow a).add (h.mul T)).add (.const _ 6)

theorem bill_cover (a d : ℕ) : ∃ c, ∀ r t, t+1 ≤ r → cost t a d ≤ Proof.Charge.bill c r := by
  obtain ⟨e,h⟩ := cost_low (Low.ident (fun n : ℕ => n)) a d
  exact ⟨e,fun r t p => (h t).trans ((Nat.pow_le_pow_left (show t+2 ≤ 1+r by omega) _).trans
    (Nat.le_mul_of_pos_left _ (by omega)))⟩

theorem arena_le_size (K : ℕ) (u : Cursor) (y : List ℚ) (i j l : ℕ) :
    arena K + 1 ≤ Proof.Charge.size K u y i j l := by
  unfold Proof.Charge.size arena budget
  rw [polynomial]
  dsimp only
  omega

end FixedPoint.Binary
