import Machine.MTOnline

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}

variable {r y : List ℚ}

variable {k e n : ℕ} {S : Type} {o : Service S} {b : S} {u : Cursor}


/-- One table and one exponent, chosen before seeing the input or
service. The count is exact for local transitions. The inequality holds
for every choice of the historical accounting counters. -/
theorem lowering (k : ℕ) :
    ∃ (M : Machine) (c : ℕ), ∀ (x : Input) (S : Type) (o : Service S) (b : S),
      Simulation (ceiling x k) (ceiling x k) x o b →
      let v := run x k o b
      ∃ y n, v.2 = .answer y ∧ OnlineRun M o b x y v.1.past n ∧
        ∀ i j l, n ≤ Proof.Charge.bill c (Proof.Charge.size (ceiling x k) v.1 y i j l) := by
  obtain ⟨D⟩ := device_exists k
  obtain ⟨c,cover⟩ := bill_cover D.a D.d
  refine ⟨compile D.program,c,fun x S o b sim => ?_⟩
  obtain ⟨y,e,h,a⟩ := D.execute sim
  obtain ⟨n,t,u⟩ := Path.online a.lower rfl h
  exact ⟨y,n,e,u,fun i j l => t.trans (cover _ _ (arena_le_size _ _ _ i j l))⟩

theorem low_poly {I : Type} {s f : I → ℕ} (h : Low s f) (p : Polynomial ℕ) :
    Low s (fun i => p.eval (f i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).mono fun i => ?_
    rw [Polynomial.eval_add]
  | monomial n a =>
    refine ((Low.const _ a).mul (h.pow n)).mono fun i => ?_
    rw [Polynomial.eval_monomial]

theorem raw_bound (k c : ℕ) : ∃ d, ∀ x : Input,
    (Proof.Charge.time k c).eval (inputSize x) ≤ ((code x).length+2)^d :=
  low_poly (Has.ident (fun x : Input => x)).inputLow _

/-- Direct observable guarantee on the binary machine. The first
time bound is the actual-run tariff. The next bounds depend only
on the original input parameters and the length of the input word. -/
def Certified (k c d : ℕ) (M : Machine) (x : Input) (o : Service S) (b : S) (y : List ℚ) :=
  let v := run x k o b
  v.2 = .answer y ∧ Proof.Charge.Measured x k v.1 y ∧
  v.1.past.length ≤ (totalCost k).eval (inputSize x) ∧
  ∃ n, OnlineRun M o b x y v.1.past n ∧
    (∀ i j l, n ≤ Proof.Charge.bill c (Proof.Charge.size (ceiling x k) v.1 y i j l)) ∧
    n ≤ (Proof.Charge.time k c).eval (inputSize x) ∧ n ≤ ((code x).length+2)^d

theorem implementation (k : ℕ) :
    ∃ (M : Machine) (c d : ℕ), ∀ (x : Input) (S : Type) (o : Service S) (b : S) (y : List ℚ),
      let v := run x k o b
      Nonempty (Simulation (ceiling x k) (ceiling x k) x o b) →
      v.1.past.length ≤ (totalCost k).eval (inputSize x) →
      v.2 = .answer y → Proof.Charge.Measured x k v.1 y →
      Certified k c d M x o b y := by
  obtain ⟨M,c,h⟩ := lowering k
  obtain ⟨d,l⟩ := raw_bound k c
  refine ⟨M,c,d,?_⟩
  intro x S o b y v sim cnt e ms
  obtain ⟨a,n,g,t,r⟩ := h x S o b sim.some
  have eq : a = y := Online.Exit.answer.inj (g.symm.trans e)
  subst a
  obtain ⟨i,j,u,_,_,p⟩ := ms.2.2.2
  have bound := (r i j u).trans (p c)
  exact ⟨e,ms,cnt,n,t,r,bound,bound.trans (l x)⟩

end FixedPoint.Binary
