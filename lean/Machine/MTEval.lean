import Machine.MTHeap

namespace FixedPoint.Binary

open Online
variable {I : Type} {u : I → Tree} {a b : I → ℕ} {m : I → Mem} {x y : I → Key}
  {h : I → Heap} {z : I → List ℚ}


/-- The expression tree is fixed at compilation. All runtime reads
come from the heap and the immediately preceding service answer. -/
theorem Has.val (p : Has u m) (e : E) : Has u (fun i => Online.val (m i) e) := by
  induction e with
  | lit n => exact Has.const _ (n:ℚ)
  | get k _ _ _ a b c => exact (Has.makeKey k a.qFloor b.qFloor c.qFloor).fetch p.memory.fst
  | reply _ a => exact p.memory.snd.index a.qFloor 0
  | op o _ _ a b => exact Has.alu o a b
  | round b _ a => exact Has.conversion b a

theorem mass_fetch (k : Key) (l : Heap) :
    mass (fetch k l) ≤ mass l + mass (0:ℚ) := by
  induction l with
  | nil => rw [fetch];omega
  | cons z l ih =>
    rcases z with ⟨x,q⟩
    rw [mass_cons,mass_pair,fetch]
    split <;> omega

abbrev Reader := Mem × ℕ × List ℚ
def wireAt (m : Mem) (j : ℕ) := fetch ⟨"1/wire",j,0,0⟩ m.heap
def readStep (x : Reader) : Reader :=
  (x.1,x.2.1-1,wireAt x.1 (x.2.1-1) :: x.2.2)
def readSpace (x : Reader) :=
  mass x.1 + (mass x.1+mass (0:ℚ)+5)*x.2.1 + mass x.2.2 + 3

theorem mass_mem (m : Mem) : mass m = mass m.heap + mass m.reply + 1 := Tree.fork_size _ _

theorem reader_fits (x : Reader) : mass x ≤ readSpace x := by
  have l := mass_nat x.2.1
  have := size_le_val x.2.1
  simp only [readSpace,mass_prod,Nat.add_mul]
  omega

theorem reader_smaller (x : Reader) (hx : 0 < x.2.1) : readSpace (readStep x) ≤ readSpace x := by
  rcases x with ⟨m,_|n,t⟩
  · contradiction
  simp only [readSpace,readStep,Nat.succ_sub_one,mass_cons,Nat.mul_succ,wireAt]
  have := mass_fetch ⟨"1/wire",n,0,0⟩ m.heap
  have := mass_mem m
  omega

theorem Has.data (p : Has u m) (q : Has u a) (v : Low (width u) a) :
    Has u (fun i => Online.data (m i) (a i)) := by
  let pack := fun x : Reader => x
  let out := fun x : Reader => Online.data x.1 x.2.1 ++ x.2.2
  have H := Has.ident pack
  have n := H.snd.fst.sub (.const _ 1)
  have r := (Has.makeKey "1/wire" n (.const _ 0) (.const _ 0)).fetch H.fst.memory.fst
  have d := (p.small.add (.const _ (mass (0:ℚ)))).add (.const _ 5)
  have k : Has u (fun i => out (m i,a i,[])) := by
    refine iterate (fun i => (m i,a i,[])) pack (fun x => decide (0 < x.2.1))
      (fun x => readStep x) (fun x => x.2.1) readSpace out
      (p.pair (q.pair (.const _ []))) v
      (((p.small.add (d.mul v)).add (.const _ 1)).add (.const _ 3)) reader_fits ?_
      (fun x => reader_smaller _ (of_decide_eq_true x.property)) H.snd.fst.pos
      ((H.fst.pair (n.pair (r.cons H.snd.snd))).reindex Subtype.val) ?_ ?_
    · intro x
      exact Nat.sub_lt (of_decide_eq_true x.property) (by decide)
    · rintro ⟨⟨m,_|n,t⟩,hx⟩
      · contradiction
      simp [out,Online.data,readStep,List.range_succ,wireAt]
    · refine (H.snd.snd.reindex Subtype.val).congr ?_
      rintro ⟨⟨m,_|n,t⟩,hx⟩
      · rfl
      simp at hx
  exact k.congr fun _ => List.append_nil _

end FixedPoint.Binary
