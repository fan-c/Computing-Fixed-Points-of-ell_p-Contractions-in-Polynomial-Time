import Machine.SimTraffic

/-! An explicit tariff on the counters of the actual online machine,
its accepted transcript, final image, and output. Binary lowering is
kept separate. No unrestricted oracle time enters this charge. -/
namespace FixedPoint.Online.Proof
namespace Charge
variable {S : Type} {o : Service S} {x : Input} {u : Cursor}
  {F : (Fin x.d → ℝ) → Fin x.d → ℝ}

/-- One traversal charge per dispatch, primitive, probe, service and
payload/output bit. Include the word and arena bounds for the lowering
tariff even if a particular execution never fills them. -/
noncomputable def size (K : ℕ) (u : Cursor) (y : List ℚ) (i j l : ℕ) :=
  let z := resume K K solver u.current
  let w := width K K (budget K)
  1 + K + w + (image w u.current.mem).length +
    (i+z.ticks) + (j+z.ops) + (l+z.probes) + u.past.length +
    traffic (base K K) u + (y.flatMap (TM.pack (base K K))).length

def allowance {R : Type} [CommSemiring R] (K A : R) :=
  let b := K + 2*K + 5
  let w := (b+1)*A
  let r := 5+A+K+2
  1 + K + w + r*(2*w+3) + A + A + A*r + A +
    A*(2*K*(2*b+3)) + K*(2*b+3)

noncomputable def bound (k : ℕ) : Polynomial ℕ :=
  allowance (Polynomial.X^(k+1)) (totalCost k)

theorem bound_eq (x : Input) (k : ℕ) :
    (bound k).eval (inputSize x) = allowance (ceiling x k) (budget (ceiling x k)) := by
  have h : (totalCost k).eval (inputSize x) = budget (ceiling x k) := by
    rw [total_eq,budget,polynomial]
  unfold bound allowance
  simp [h]
  rfl

/-- Tariff of at most (1+s)^c binary steps per charged item, including
calls. This is a cost model, not an implementation of the primitives. -/
def bill (c s : ℕ) := s * (1+s)^c

noncomputable def time (k c : ℕ) : Polynomial ℕ :=
  bound k * (1+bound k)^c

def Measured (x : Input) (k : ℕ) (u : Cursor) (y : List ℚ) :=
  let K := ceiling x k
  Costs K K x u ∧ Packet K K y ∧
  (∀ r ∈ u.past, Packet K K r.1.data ∧ Packet K K r.2) ∧
  ∃ i j l, Reached K K x u i j l ∧
    size K u y i j l ≤ (bound k).eval (inputSize x) ∧
    ∀ c, bill c (size K u y i j l) ≤ (time k c).eval (inputSize x)

theorem measured {k : ℕ} {b : S} {y : List ℚ} (h : Honest x.d F o)
    (a : (run x k o b).2 = .answer y) : Measured x k (run x k o b).1 y := by
  let K := ceiling x k
  let v := (run x k o b).1
  obtain ⟨play,last,cost⟩ := running (x:=x) h k b
  have d := sized x k
  have out := result_packet d play (last.2 _ a)
  refine ⟨cost,out,(packets d play).2,?_⟩
  obtain ⟨_,_,len,_,im,i,j,l,reached,ticks,ops,probes⟩ := cost
  have t := exchanged d play
  have s : size K v y i j l ≤ (bound k).eval (inputSize x) := by
    rw [bound_eq,size]
    rw [TM.stackSpace]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl im) ticks) ops)
      probes) len) t) (Nat.mul_le_mul_right _ out.1)
  refine ⟨i,j,l,reached,s,fun c => ?_⟩
  rw [time,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one]
  exact Nat.mul_le_mul s (Nat.pow_le_pow_left (Nat.add_le_add_left s _) _)

end Charge
end FixedPoint.Online.Proof
