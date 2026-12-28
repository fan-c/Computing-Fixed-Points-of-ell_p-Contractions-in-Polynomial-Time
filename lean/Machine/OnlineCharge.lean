import Machine.OnlineDispatch

/-! Charge address generation even for nested indirect indexing. The
list scans can stop as soon as the record is found. For the wire we
reserve K such scans on each output port. -/
namespace FixedPoint.Online

def probes (m : Mem) : E → ℕ
  | .lit _ => 0
  | .get a i j k => probes m i + probes m j + probes m k +
      locate (address m a i j k) m.heap + 1
  | .reply i => probes m i + min ⌊val m i⌋₊ m.reply.length + 1
  | .op _ x y => probes m x + probes m y
  | .round _ x => probes m x

theorem locate_le (a : Key) (l : Heap) : locate a l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons p s ih =>
    rcases p with ⟨x,y⟩
    rw [locate,List.length_cons]
    split <;> omega

theorem probe_count {m : Mem} {M : ℕ} (h : m.heap.length + m.reply.length + 1 ≤ M)
    (e : E) : probes m e ≤ nodes e * M := by
  induction e with
  | get a i j k u v z =>
    have := locate_le (address m a i j k) m.heap
    rw [probes,nodes];simp only [add_mul];omega
  | reply i u =>
    rw [probes,nodes,add_mul];omega
  | _ => simp only [probes,nodes,add_mul]; omega

def wires (K : ℕ) : Frame → ℕ
  | .exec (.call _ _) | .exec (.finish _) => K
  | _ => 0

def scans (K : ℕ) (m : Mem) (f : Frame) :=
  ((operands f).map (probes (env m f))).sum + wires K f * (m.heap.length+1)

theorem scan_count {M : ℕ} {m : Mem} (h : m.heap.length + m.reply.length + 2 ≤ M)
    (K : ℕ) (f : Frame) : scans K m f ≤ bill K f * M := by
  have v : (env m f).heap.length + (env m f).reply.length + 1 ≤ M := by
    cases f with
    | exec a => simp only [env];omega
    | iter _ _ n => cases n <;> simp [env,push] <;> omega
  have z (l : List E) : (l.map (probes (env m f))).sum ≤ (l.map nodes).sum * M := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add (probe_count v x) ih
  have u : ((operands f).map nodes).sum + wires K f ≤ bill K f := by
    cases f with
    | exec c => cases c <;> simp [operands,wires,bill,price] <;> omega
    | iter _ _ n => cases n <;> simp [operands,wires,bill]
  apply le_trans _ (Nat.mul_le_mul_right M u)
  rw [add_mul]
  exact Nat.add_le_add (z _) (Nat.mul_le_mul_left _ (by omega))

structure Meter where
  event : Event
  ticks : ℕ
  ops : ℕ
  probes : ℕ

def toll (K w : ℕ) (s : State) (z : Meter) : Meter :=
  match s.todo with
  | [] => z
  | f::_ => ⟨z.event,z.ticks+1,z.ops+TM.work (emitted w s.mem f),
      z.probes+scans K s.mem f⟩

theorem toll_event (K w : ℕ) (s : State) (z : Meter) :
    (toll K w s z).event = z.event := by
  unfold toll;split <;> rfl

def Billed (z : Meter) (n M : ℕ) :=
  z.ticks ≤ n ∧ z.ops ≤ n ∧ z.probes ≤ n*M

theorem bill_toll {K w n M : ℕ} {s : State} {z : Meter}
    (u : Billed z n M) (h : s.mem.heap.length + s.mem.reply.length + 2 ≤ M) :
    Billed (toll K w s z) (fee K s+n) M := by
  rcases s with ⟨_|⟨f,fs⟩,m⟩
  · simpa [toll,fee] using u
  have p := bill_pos K f
  have r := emitted_bound K w m f
  have t := scan_count (m:=m) h K f
  simp only [Billed,toll,fee,add_mul] at u ⊢
  omega

end FixedPoint.Online
