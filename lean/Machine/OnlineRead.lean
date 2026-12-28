import Machine.OnlineFlow
import Machine.TMSimulation

/-! Address resolution and concrete loads on the binary replay device.
The two zero sentinels implement the source default. -/
namespace FixedPoint.Online
open Bits

def locate (a : Key) : Heap → ℕ
  | [] => 0
  | (p,_)::s => if a == p then 0 else locate a s + 1

def records (m : Mem) := m.heap.map Prod.snd ++ 0::(m.reply ++ [0])
def answerSlot (m : Mem) (i : ℕ) := m.heap.length + 1 + min i m.reply.length
def image (w : ℕ) (m : Mem) : TM.Tape := (records m).flatMap (TM.pack w)

theorem image_length (w : ℕ) (m : Mem) :
    (image w m).length = (m.heap.length + m.reply.length + 2) * TM.span w := by
  rw [image,TM.stackSpace]
  simp only [records,List.length_append,List.length_map,List.length_cons,List.length_nil]
  congr 1

theorem locate_get (a : Key) (m : Mem) :
    (records m)[locate a m.heap]? = some (fetch a m.heap) := by
  rcases m with ⟨h,r⟩
  induction h with
  | nil => simp [records,locate,fetch]
  | cons p t ih =>
    rcases p with ⟨b,x⟩
    by_cases e : (a == b) = true <;> simp [records,locate,fetch,e] at ih ⊢
    exact ih

theorem answer_get (i : ℕ) (m : Mem) :
    (records m)[answerSlot m i]? = some (m.reply[i]?.getD 0) := by
  rw [records,answerSlot,List.getElem?_append_right (by simp;omega),List.length_map,
    show m.heap.length+1+min i m.reply.length-m.heap.length = min i m.reply.length+1 by omega,
    List.getElem?_cons_succ]
  by_cases t : i < m.reply.length
  · rw [min_eq_left t.le,List.getElem?_append_left t,List.getElem?_eq_getElem t];rfl
  · rw [min_eq_right (by omega),List.getElem?_append_right le_rfl,
      List.getElem?_eq_none (by omega : m.reply.length ≤ i)]
    simp

theorem binary_read {q : ℚ} {w i : ℕ} {l : List ℚ} (e : l[i]? = some q)
    (u : Short w q) :
    TM.read w (i*TM.span w) (l.flatMap (TM.pack w)) = some q := by
  induction l generalizing i with
  | nil => simp at e
  | cons a s ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      subst a
      simp [TM.read,TM.scan,TM.parse_pack (TM.fitsWord u)]
    | succ i =>
      simp only [List.getElem?_cons_succ] at e
      have t (o p : TM.Tape) (n : ℕ) :
          TM.scan (o.length+n) (o++p) = TM.scan n p := by
        induction o with
        | nil => simp
        | cons a o ho => simp [Nat.succ_add,TM.scan,ho]
      rw [Nat.succ_mul,add_comm,TM.read,List.flatMap_cons]
      have v := t (TM.pack w a) (s.flatMap (TM.pack w)) (i*TM.span w)
      rw [TM.pack_len] at v
      rw [v]
      exact ih e

def address (m : Mem) (s : String) (i j k : E) : Key :=
  ⟨s,⌊val m i⌋₊,⌊val m j⌋₊,⌊val m k⌋₊⟩

/-- Subscripts are calculated online by val and charged by nodes.
Heap probes then inspect the current records in order. -/
def emit (m : Mem) (w : ℕ) : E → List TM.Op
  | .lit n => [.lit n]
  | .get s i j k => [.load (locate (address m s i j k) m.heap * TM.span w)]
  | .reply i => [.load (answerSlot m ⌊val m i⌋₊ * TM.span w)]
  | .op o x y => emit m w x ++ emit m w y ++ [.bin o]
  | .round b x => emit m w x ++ [.round b]

theorem emit_work (m : Mem) (w : ℕ) (e : E) : TM.work (emit m w e) ≤ nodes e := by
  induction e <;> simp only [emit,nodes,TM.work_app,TM.work_cons,TM.work_nil,TM.cost] <;> omega

end FixedPoint.Online
