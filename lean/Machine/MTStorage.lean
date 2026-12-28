import Machine.MTRoom

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}


def item (r : ℕ) := static+100*r+120
def chunk (r : ℕ) := (item r+1)*(r+5)+1
def buffer (r : ℕ) := 4*chunk r+16*r+64

theorem fits_rat {z : ℚ} (h : TM.widthOK (base K K) z) :
    mass z ≤ 36*K+77 := by
  have v {n w : ℕ} (t : n ≤ 2^w) : n.log2 ≤ w := by
    have p := Nat.size_le_size t
    rw [Nat.size_pow] at p
    rw [log_run];omega
  have a := v h.1
  have b := v h.2
  unfold base at a b
  have := rat_mass z
  omega

theorem chunk_le {A : Type} [Form A] {l : List A} (h : l.length ≤ arena K+5)
    (q : ∀ z ∈ l, mass z ≤ item (arena K)) : mass l ≤ chunk (arena K) :=
  (mass_list _ _ q).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

theorem packet_le {l : List ℚ} (h : Proof.Packet K K l) : mass l ≤ chunk (arena K) := by
  have := cap_le K
  refine chunk_le (h.1.trans (by omega)) fun x hx => ?_
  have := fits_rat (h.2 x hx)
  unfold item;omega

theorem request_le (h : Proof.Packet K K q.data) : mass q ≤ buffer (arena K) := by
  have e : portId q.port ≤ 5 := by cases q.port <;> decide
  have := mass_nat (portId q.port)
  have := size_le_val (portId q.port)
  have := packet_le h
  change mass (portId q.port,q.data) ≤ _
  rw [mass_pair,buffer]
  omega

theorem frame_le (h : label f ∈ table) (p : Bound K f) : mass f ≤ item (arena K) := by
  have a : indexOf (label f) < table.length := List.idxOf_lt_length_of_mem h
  have b : (counters f).1 + (counters f).2 ≤ K := by
    cases f with
    | exec => exact Nat.zero_le _
    | iter => exact p
  have := cap_le K
  have := mass_nat (indexOf (label f))
  have := size_le_val (indexOf (label f))
  have := mass_nat (counters f).1
  have := size_le_val (counters f).1
  have := mass_nat (counters f).2
  have := size_le_val (counters f).2
  change mass (indexOf (label f),counters f) ≤ _
  rw [mass_pair,mass_prod,item,static]
  omega

theorem frame_count (K : ℕ) (l : List Online.Frame) : l.length ≤ due K l := by
  induction l with
  | nil => exact le_rfl
  | cons f l ih =>
    rw [List.length_cons,due_cons]
    have p : 0 < Online.weight K f := by
      cases f with
      | exec a => cases a <;> simp [Online.weight,price]
      | iter => simp [Online.weight]
    omega

theorem Room.stack (h : Room K s) : mass s.todo ≤ chunk (arena K) := by
  have := (frame_count _ _).trans (h.dueLe.trans (price_le K))
  exact chunk_le (by omega) fun _ hf => frame_le (h.listed _ hf) (h.sound.counters _ hf)

theorem Room.heapRoom (h : Room K s) : mass s.mem.heap ≤ chunk (arena K) := by
  have := h.count
  have := price_le K
  have := cap_le K
  refine chunk_le (by omega) fun r hr => ?_
  have n := h.keys _ hr
  have a := h.sound.narrow r.2
    (List.mem_append_left _ (List.mem_map_of_mem (f:=Prod.snd) hr))
  have := fits_rat (TM.fitsWord a)
  rw [mass_prod,item]
  unfold keyRoom at n
  omega

theorem Room.replyRoom (h : Room K s) : mass s.mem.reply ≤ chunk (arena K) := by
  refine packet_le ⟨h.sound.limit,fun r hr => TM.fitsWord (h.sound.narrow _ ?_)⟩
  exact List.mem_append_right _ (.tail _ (List.mem_append_left _ hr))

theorem input_le (x : Input) (k : ℕ) : mass x ≤ 8*arena (ceiling x k) := by
  have h : inputSize x ≤ ceiling x k := by
    rw [ceiling,pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos (by unfold inputSize;omega) _)
  exact (input_mass x).trans (Nat.mul_le_mul_left _ (h.trans (cap_le _)))

theorem Room.bits {k : ℕ} (h : Room (ceiling x k) s) :
    (encoded x s).size ≤ buffer (arena (ceiling x k)) := by
  change mass (runningState x s) ≤ _
  simp only [runningState,saved,mass_pair,buffer]
  have := input_le x k
  have := h.stack
  have := h.heapRoom
  have := h.replyRoom
  omega

end FixedPoint.Binary
