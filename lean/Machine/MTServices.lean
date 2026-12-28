import Machine.MTResults

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}

variable {r y : List ℚ}

variable {k e n : ℕ} {S : Type} {o : Service S} {b : S} {u : Cursor}


def traffic (l : Log) := (l.map fun p => p.1.length+p.2.length+1).sum
def load (k : ℕ) (x : Input) :=
  let K := ceiling x k
  let A := price K solver
  let B := buffer (arena K)
  A*(2*B+1)+B

theorem sum_bound {w : List ℕ} {n : ℕ} (h : ∀ i ∈ w, i ≤ n) : w.sum ≤ w.length*n := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons,List.sum_cons,Nat.succ_mul,Nat.add_comm (_*n)]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun _ ht => h _ (.tail _ ht))

variable {c d : ℕ} {M : Machine}

/-- Count both directions of every actual exchange, one oracle action
per packet, and the output length in the machine's own encoding. -/
theorem Certified.payload (h : Certified k c d M x o b y) :
    traffic (chronology (run x k o b).1.past) + (code y).length ≤ load k x := by
  let K := ceiling x k
  let l := (run x k o b).1.past
  have a := h.2.2.1
  rw [total_eq] at a
  have t : ∀ p ∈ l, Proof.Packet K K p.1.data ∧ Proof.Packet K K p.2 := h.2.1.2.2.1
  have e : mass y ≤ buffer (arena K) := by
    have := packet_le (K:=K) h.2.1.2.1
    unfold buffer;omega
  refine Nat.add_le_add ?_ e
  unfold traffic
  refine le_trans (sum_bound (n:=2*buffer (arena K)+1) ?_) (Nat.mul_le_mul_right _ ?_)
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    have z := t r (List.mem_reverse.mp hr)
    have w := request_le (q:=r.1) z.1
    have j := packet_le z.2
    change mass r.1 + mass r.2 + 1 ≤ _
    unfold buffer at *
    omega
  simpa only [List.length_map,chronology,List.length_reverse] using a

theorem polynomial_load (k : ℕ) : Low (fun x : Input => (code x).length) (load k) := by
  have L := Has.ident (fun x : Input => x)
  have h := L.capLow k
  have p := low_poly h (poly solver)
  simp only [polynomial] at p
  have b := ((h.add ((Low.const _ 2).mul h)).add (.const _ 5)).add (.const _ 1)
  have v := buffer_low (h.add (b.mul p))
  exact (p.mul (((Low.const _ 2).mul v).add (.const _ 1))).add v

/-- Composition with an external implementation. Its chronological
list of charges includes one entry per serviced packet. No such
charge is assumed for the controller itself. -/
theorem withServices (k d j : ℕ) :
    ∃ e, ∀ (c : ℕ) (M : Machine) (x : Input) (S : Type) (o : Service S) (b : S)
      (y : List ℚ), Certified k c d M x o b y →
      ∀ w : List ℕ, w.length = (run x k o b).1.past.length →
      (∀ t ∈ w, t ≤ ((code x).length+2)^j) →
      ∃ n, OnlineRun M o b x y (run x k o b).1.past n ∧
        n + traffic (chronology (run x k o b).1.past) + (code y).length + w.sum ≤
        ((code x).length+2)^e := by
  let len := fun x : Input => (code x).length
  have h := (Low.ident len).add (.const _ 2)
  have f := low_poly (Has.ident (fun x : Input => x)).inputLow (totalCost k)
  obtain ⟨e,z⟩ := ((h.pow d).add (polynomial_load k)).add (f.mul (h.pow j))
  refine ⟨e,?_⟩
  intro c M x S o b y cert w hw tw
  have t := (sum_bound tw).trans (Nat.mul_le_mul_right _ (hw.le.trans cert.2.2.1))
  obtain ⟨n,g,_,_,v⟩ := cert.2.2.2
  refine ⟨n,g,?_⟩
  rw [Nat.add_assoc n]
  exact (Nat.add_le_add (Nat.add_le_add v cert.payload) t).trans (z x)

end FixedPoint.Binary
