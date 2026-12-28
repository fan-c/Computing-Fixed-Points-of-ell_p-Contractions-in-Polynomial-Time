import Machine.OnlineEmit

namespace FixedPoint.Online
open Bits

def base (K W : ℕ) := K+2*W+5
def Bound (K : ℕ) : Frame → Prop
  | .exec _ => True
  | .iter _ i n _ _ => i+n ≤ K

structure Stable (K W : ℕ) (s : State) : Prop where
  narrow : Within s.mem (base K W)
  limit : s.mem.reply.length ≤ K
  counters : ∀ f ∈ s.todo, Bound K f

variable {K W i j : ℕ} {m : Mem} {s t : State}

theorem Within.push_cell {x : ℚ} {b : ℕ} (h : Within m b) (a : Key)
    (u : Short b x) : Within (push m a x) b := by
  change ∀ y ∈ x :: records m, Short b y
  intro y hy
  rcases List.mem_cons.mp hy with rfl|e
  · exact u
  · exact h y e

theorem Within.push_counter (h : Within m (base K W)) (a : String) (v : i ≤ K) :
    Within (push m ⟨a,0,0,0⟩ i) (base K W) := by
  apply h.push_cell
  rw [Rat.cast_natCast]
  exact (small (Nat.lt_two_pow_self (n:=i)).le).up (by unfold base;omega)

theorem Within.newReply (h : Within m (base K W)) (r : List ℚ)
    (hr : ∀ x ∈ r, bitsOK W x) : Within ⟨m.heap,r⟩ (base K W) := by
  intro x hx
  simp only [records,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with u|u|u|u
  · exact h x (by simp [records,u])
  · exact h x (by simp [records,u])
  · exact (fromGuard (hr x u)).up (by unfold base;omega)
  · exact h x (by simp [records,u])

theorem boot_ok {d : ℕ} {p eps : ℚ} (a : C) (snap : Bool)
    (hd : d ≤ K) (hp : bitsOK W p) (he : bitsOK W eps) :
    Stable K W (boot K a d p eps snap) := by
  have nat (x : ℕ) (u : x ≤ K) : Short (base K W) x :=
    (small (Nat.lt_two_pow_self (n:=x)).le).up (by unfold base;omega)
  refine ⟨?_,Nat.zero_le _,by simp [boot,Bound]⟩
  intro x hx
  simp only [records,boot,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Rat.cast_natCast];exact nat _ le_rfl
  · rw [Rat.cast_natCast];exact nat _ hd
  · exact (fromGuard hp).up (by unfold base;omega)
  · exact (fromGuard he).up (by unfold base;omega)
  · split
    · rw [Rat.cast_one];exact one.up (Nat.zero_le _)
    · rw [Rat.cast_zero];exact zero.up (Nat.zero_le _)
  all_goals rw [Rat.cast_zero];exact zero.up (Nat.zero_le _)

def Continues (K W : ℕ) : Event → Prop
  | .next u | .ask _ u => Stable K W u
  | _ => True

theorem preserve (h : Stable K W s) : Continues K W (step K W s) := by
  rcases s with ⟨_|⟨f,fs⟩,m⟩
  · trivial
  obtain ⟨a,b,c⟩ := h
  change Within m _ at a
  change m.reply.length ≤ K at b
  have u : Bound K f := c _ List.mem_cons_self
  have v : ∀ t ∈ fs, Bound K t := fun t ht => c _ (List.mem_cons_of_mem _ ht)
  cases f with
  | exec cmd =>
    cases cmd <;> simp only [step,dispatch] <;> (try split) <;>
      simp only [Continues] <;> try trivial
    · exact ⟨a,b,v⟩
    · rename_i ok
      exact ⟨a.push_cell _ ((fromGuard ok).up (by unfold base;omega)),b,v⟩
    · exact ⟨a,b,List.forall_mem_cons.mpr ⟨trivial,List.forall_mem_cons.mpr ⟨trivial,v⟩⟩⟩
    · exact ⟨a,b,List.forall_mem_cons.mpr ⟨trivial,v⟩⟩
    · exact ⟨a,b,List.forall_mem_cons.mpr ⟨trivial,v⟩⟩
    · rename_i ok
      exact ⟨a,b,List.forall_mem_cons.mpr ⟨by rw [Bound,zero_add];exact ok,v⟩⟩
    · exact ⟨a.newReply [] (by simp),Nat.zero_le _,v⟩
    · exact ⟨a,b,v⟩
  | iter name i n g body =>
    cases n with
    | zero => exact ⟨a,b,v⟩
    | succ n =>
      rw [Bound] at u
      simp only [step,dispatch]
      split
      · refine ⟨a.push_counter name (by omega),b,?_⟩
        exact List.forall_mem_cons.mpr ⟨trivial,List.forall_mem_cons.mpr ⟨by rw [Bound];omega,v⟩⟩
      · exact ⟨a,b,v⟩

theorem supplied {r : List ℚ} (h : Stable K W s) (e : respond K W s r = some t) :
    Stable K W t := by
  unfold respond at e
  split at e
  · rename_i u
    cases e
    exact ⟨h.narrow.newReply r (List.all_eq_true.mp u.2),u.1,h.counters⟩
  · contradiction

end FixedPoint.Online
