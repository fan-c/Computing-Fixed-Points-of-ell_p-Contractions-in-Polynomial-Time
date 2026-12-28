import Machine.TMSimulation
import Legacy.TMGames

namespace FixedPoint.TM
open Bits Tariff

variable {b : Size} {D : Band b} {n i k w : ℕ} {h : Tape}

theorem margin (b : Size) (w n : ℕ) :
    let k := region w (slots b n)
    w < k ∧ b.H ≤ k ∧ 7 ≤ k ∧ 2*n ≤ k ∧
      2*span w + 4*((b.H+1)*n*span w) ≤ k := by
  let u := slots b n
  have a : b.H+1 ≤ u := Nat.le_mul_of_pos_right _ (by omega)
  have z : 4*n+4 ≤ u := Nat.le_mul_of_pos_left _ (by omega)
  have c : u ≤ u*stride w u := Nat.le_mul_of_pos_right _ (by unfold stride;omega)
  have d : stride w u ≤ u*stride w u := Nat.le_mul_of_pos_left _ (by omega)
  have y : w < stride w u := by unfold stride;omega
  have v := Nat.mul_le_mul_left u (show span w ≤ stride w u by unfold span stride;omega)
  have g : 2*span w + 4*((b.H+1)*n*span w) ≤ u*span w := by
    rw [← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold u slots;nlinarith)
  change w < u*stride w u + 1 ∧ b.H ≤ _ ∧ 7 ≤ _ ∧ 2*n ≤ _ ∧ _ ≤ u*stride w u + 1
  have := b.ample
  unfold region
  change w < u*stride w u + 1 ∧ b.H ≤ u*stride w u+1 ∧ 7 ≤ u*stride w u+1 ∧ 2*n ≤ u*stride w u+1 ∧ _
  omega

theorem packet_small {bs : List Packet} {p : Packet} (h : p ∈ bs) :
    p.request.length + p.answer.length ≤ traffic bs := by
  induction bs with
  | nil => contradiction
  | cons a l ih =>
    change _ ≤ a.request.length+a.answer.length + traffic l
    rcases List.mem_cons.mp h with rfl | e
    · omega
    · exact (ih e).trans (Nat.le_add_left _ _)

def start (a : Trace D h n) : Machine :=
  binary (D.W 32) (region (D.W 32) (slots b n)) a.ops ⟨h,[],a.bus⟩

def stop (a : Trace D h n) : Machine := ⟨[],a.out,[],[]⟩

theorem launch (a : Trace D h n) (entry : h.length ≤ 2*span (D.W 32)) :
    let w := D.W 32
    let k := region w (slots b n)
    a.out.length ≤ k ∧ work a.ops ≤ 2*n ∧
    (start a).code.length ≤ 2*n*(5+3*k+k*k) ∧ (start a).bus.length ≤ 2*n*(4*k) ∧
    ∃ copies ≤ work a.ops * (64*(k+1)^3),
      drive w k (2*n) (start a) = some ⟨work a.ops,copies,stop a⟩ := by
  intro w k
  obtain ⟨z,_,g,m,t⟩ := margin b w n
  have v : a.out.length ≤ k := by
    have r := a.room
    unfold k w at *
    omega
  have safe : Safe w k ⟨h,[],a.bus⟩ := by
    refine ⟨by simp,fun p e => ⟨(a.tags p e).trans g,?_⟩⟩
    exact (packet_small e).trans (a.channel.trans ((Nat.le_add_left _ _).trans t))
  have e : run w a.ops ⟨h,[],a.bus⟩ = some ⟨a.out,[],[]⟩ := by simpa using a.correct []
  have c := a.visits
  have l : a.bus.length ≤ 2*n := (show a.bus.length ≤ work a.ops by simpa using (direction safe e).2).trans c
  obtain ⟨code,ok⟩ := simulate safe z (by simp;exact c.trans m) rfl v e c
  exact ⟨v,c,code.trans (Nat.mul_le_mul_right _ c),
    (messageSpace safe.bus).trans (Nat.mul_le_mul_right _ l),ok⟩

/-- Directory of result registers. The index is a natural coordinate
ordinal. One fixed-length field gives the bit offset in the heap. -/
def output (w k : ℕ) (directory : Tape) (v : Machine) (i : ℕ) : Option ℚ := do
  let t ← scan (i*k) directory
  let (p,_) ← fetch k t
  read w p v.heap

theorem indexed {is : List ℕ} (e : i < is.length) (u : is[i] ≤ k) :
    ∃ t, scan (i*k) (fields k is) = some t ∧
      ∃ a, fetch k t = some (is[i],a) := by
  induction is generalizing i with
  | nil => simp at e
  | cons n ns ih =>
    cases i with
    | zero =>
      refine ⟨fields k (n::ns),by simp [scan],fields k ns,?_⟩
      simp only [fields,List.flatMap_cons,List.getElem_cons_zero]
      exact fetch_field (u.trans_lt Nat.lt_two_pow_self) _
    | succ i =>
      have d : i < ns.length := by simpa using e
      obtain ⟨t,g,v⟩ := ih d (by simpa using u)
      have skip (l : Tape) : scan (l.length+i*k) (l++fields k ns) = some t := by
        induction l with
        | nil => simpa using g
        | cons _ _ y => rw [List.length_cons,Nat.succ_add,List.cons_append,scan];exact y
      refine ⟨t,?_,v⟩
      rw [Nat.succ_mul,add_comm]
      simpa only [field_len,fields,List.flatMap_cons] using skip (field k n)

theorem directory_read {is : List ℕ} {q : ℚ} {v : Machine}
    (e : i < is.length) (u : is[i] ≤ k) (g : read w is[i] v.heap = some q) :
    output w k (fields k is) v i = some q := by
  obtain ⟨t,y,a,z⟩ := indexed e u
  simp [output,y,z,g]

end FixedPoint.TM
