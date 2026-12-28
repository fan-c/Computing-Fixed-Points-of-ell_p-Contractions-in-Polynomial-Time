import Machine.MTIndex

namespace FixedPoint.Binary

open Online
variable {I : Type} {u : I → Tree} {a b : I → ℕ} {m : I → Mem} {x y : I → Key}
  {h : I → Heap} {z : I → List ℚ}


def fields (x : Key) := (keyCode x.name,x.i,x.j,x.k)
instance : Form Key := ⟨fun x => form (fields x)⟩
instance : Form Mem := ⟨fun x => form (x.heap,x.reply)⟩

theorem Has.fieldsOf (p : Has u x) : Has u (fun i => fields (x i)) := p.code

theorem Has.makeKey {c : I → ℕ} (s : String) (p : Has u a) (q : Has u b) (r : Has u c) :
    Has u (fun i => (⟨s,a i,b i,c i⟩ : Key)) :=
  ((Has.const _ (keyCode s)).pair (p.pair (q.pair r))).code

theorem Has.keyEq (p : Has u x) (q : Has u y) : Has u (fun i => x i == y i) := by
  have l := p.fieldsOf
  have r := q.fieldsOf
  refine (((l.fst.eq r.fst).and (l.snd.fst.eq r.snd.fst)).and
    ((l.snd.snd.fst.eq r.snd.snd.fst).and (l.snd.snd.snd.eq r.snd.snd.snd))).congr fun i => ?_
  cases x i with
  | mk s a b c =>
    cases y i with
    | mk t d e f =>
      change _ = (s == t && (a == d && (b == e && c == f)))
      apply Bool.eq_iff_iff.mpr
      simp [fields,keyCode_inj.eq_iff,and_assoc]

theorem Has.memory (p : Has u m) : Has u (fun i => ((m i).heap,(m i).reply)) := p.code
theorem Has.newMem (p : Has u h) (q : Has u z) :
    Has u (fun i => (⟨h i,z i⟩ : Mem)) := (p.pair q).code
theorem Has.pushCell {v : I → ℚ} (p : Has u m) (q : Has u x) (r : Has u v) :
    Has u (fun i => Online.push (m i) (x i) (v i)) :=
  ((q.pair r).cons p.memory.fst).newMem p.memory.snd

def blankCell : Key × ℚ := (⟨"",0,0,0⟩,0)

theorem Has.fetch (p : Has u x) (q : Has u h) :
    Has u (fun i => Online.fetch (x i) (h i)) := by
  let pack := fun t : Key × Heap => t
  let on := fun t : Key × Heap => !t.2.isEmpty && !(t.1 == (t.2.headD blankCell).1)
  let step := fun t : Key × Heap => (t.1,t.2.tail)
  let out := fun t : Key × Heap => Online.fetch t.1 t.2
  have H := Has.ident pack
  have R := H.snd.uncons blankCell
  refine iterate (fun i => (x i,h i)) pack on (fun t => step t) (fun t => t.2.length) mass out
    (p.pair q) q.lengthLow (p.pair q).small (fun _ => le_refl _) ?_ ?_
    (H.snd.nonempty.and (H.fst.keyEq R.fst.fst).not)
    ((H.fst.pair R.snd).reindex Subtype.val) ?_ ?_
  · rintro ⟨⟨a,_|⟨b,w⟩⟩,hx⟩
    · contradiction
    simp [step]
  · rintro ⟨⟨a,_|⟨b,w⟩⟩,hx⟩
    · contradiction
    simp only [step,mass_pair,mass_cons,List.tail_cons]
    omega
  · rintro ⟨⟨a,_|⟨⟨b,r⟩,w⟩⟩,hx⟩
    · contradiction
    simp [on] at hx
    simp [out,step,Online.fetch,hx]
  · refine (R.fst.snd.reindex Subtype.val).congr ?_
    rintro ⟨⟨a,_|⟨⟨b,r⟩,w⟩⟩,hx⟩
    · rfl
    simp [on] at hx
    simp [pack,out,Online.fetch,hx]

end FixedPoint.Binary
