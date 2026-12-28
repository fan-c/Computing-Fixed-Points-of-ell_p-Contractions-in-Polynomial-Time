import Machine.SimController

/-! Word bounds on the actual online transcript. These apply to every
exchange, including the unpadded arrays in the two nested games. -/
namespace FixedPoint.Online.Proof
variable {K W : ℕ} {x : Input} {u : Cursor} {s : State}
  {F : (Fin x.d → ℝ) → Fin x.d → ℝ}

def Packet (K W : ℕ) (l : List ℚ) :=
  l.length ≤ K ∧ ∀ q ∈ l, TM.widthOK (base K W) q

def WireData (K W : ℕ) : Event → Prop
  | .ask q _ => Packet K W q.data
  | .result y => Packet K W y
  | _ => True

theorem packed_data {n : ℕ} (h : Stable K W s) (v : n ≤ K) :
    Packet K W (data s.mem n) := by
  refine ⟨by simp [data,v],?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact TM.fitsWord (h.narrow.lookup (locate_get _ _))

theorem step_data (h : Stable K W s) : WireData K W (step K W s) := by
  rcases s with ⟨_|⟨f,fs⟩,m⟩
  · trivial
  cases f with
  | exec c =>
    cases c <;> simp only [step,dispatch] <;> (try split) <;>
      first | trivial | exact packed_data h (by assumption)
  | iter _ _ n =>
    cases n <;> simp only [step,dispatch] <;> (try split) <;> trivial

theorem seek_data (h : Stable K W s) : WireData K W (seek K W s).1 := by
  induction s using seek.induct K W with
  | case1 s t e ih =>
    have next := preserve h
    rw [e] at next
    rw [seek,e]
    exact ih next
  | case2 s g =>
    have l := step_data h
    rw [seek]
    cases e : step K W s with
    | next t => exact False.elim (g t e)
    | _ => rw [e] at l;exact l

theorem packets (d : x.inRange K W) (a : Play K W x F u) :
    Stable K W u.current ∧
      ∀ r ∈ u.past, Packet K W r.1.data ∧ Packet K W r.2 := by
  induction a with
  | beginAt => exact ⟨boot_ok _ _ d.1 d.2.1 d.2.2,by simp [initial]⟩
  | @extend u v q t r prev asked receive _ ih =>
    have sent := ask_source asked
    obtain ⟨_,i,j,k,session⟩ := play_session d prev
    obtain ⟨cont,t_ok,_⟩ := uniform d session
    rw [cont,sent] at t_ok
    have f := seek_data ih.1
    rw [sent] at f
    unfold replyTo at receive
    cases b : respond K W t r with
    | none => simp [b] at receive
    | some s =>
      simp [b] at receive
      subst v
      refine ⟨supplied t_ok b,List.forall_mem_cons.mpr ⟨⟨f,?_⟩,ih.2⟩⟩
      unfold respond at b
      split at b
      · rename_i h
        refine ⟨h.1,fun y e => TM.fitsWord ?_⟩
        exact (fromGuard (List.all_eq_true.mp h.2 y e)).up (by unfold base;omega)
      · contradiction

theorem result_packet {y : List ℚ} (d : x.inRange K W) (a : Play K W x F u)
    (e : interact K W x u = .answer y) :
    Packet K W y := by
  have h := seek_data (packets d a).1
  unfold interact at e
  cases k : (seek K W u.current).1 <;> rw [k,expose] at e <;> (try split at e) <;>
    first | contradiction | (cases e;rw [k] at h;exact h)

def traffic (w : ℕ) (u : Cursor) :=
  (u.past.map fun r => (r.1.data.flatMap (TM.pack w)).length +
    (r.2.flatMap (TM.pack w)).length).sum

theorem exchanged (d : x.inRange K W) (a : Play K W x F u) :
    traffic (base K W) u ≤ budget K * (2*K*TM.span (base K W)) := by
  have num := (controller d a).2.2.1
  let w := base K W
  have h (xs : List Check.Exchange) (ok : ∀ r ∈ xs, Packet K W r.1.data ∧ Packet K W r.2) :
      (xs.map fun r => (r.1.data.flatMap (TM.pack w)).length +
        (r.2.flatMap (TM.pack w)).length).sum ≤ xs.length*(2*K*TM.span w) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨⟨l,r⟩,tail⟩ := List.forall_mem_cons.mp ok
      simp only [List.map_cons,List.sum_cons,List.length_cons,TM.stackSpace]
      rw [Nat.succ_mul xs.length]
      rw [← Nat.add_mul,Nat.add_comm (_ * _) (_ * _)]
      refine Nat.add_le_add (Nat.mul_le_mul_right _ (by have := l.1;have := r.1;omega)) ?_
      simpa only [TM.stackSpace] using ih tail
  exact (h _ (packets d a).2).trans (Nat.mul_le_mul_right _ num)

end FixedPoint.Online.Proof
