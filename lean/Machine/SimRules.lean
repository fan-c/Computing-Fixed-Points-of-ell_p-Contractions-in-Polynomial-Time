import Machine.SimFrames

/-! Local cutpoints of the two fixed programs. A path ends before the
next instruction. It cannot cross a halt, a failed write or a refused
packet. -/
namespace FixedPoint.Online.Proof

variable {S : Type} (p : Env S)

inductive Path : List Frame → Point S → List Frame → Point S → Prop
  | refl {f a} : Path f a f a
  | internal {f t u} {a b d : Point S}
      (go : step p.K p.W (a.cursor f).current = .next (b.cursor t).current)
      (past : b.past = a.past) (state : b.backend = a.backend)
      (tail : Path t b u d) : Path f a u d
  | external {f t u} {a d : Point S} {q}
      (go : step p.K p.W (a.cursor f).current = .ask q ⟨t,⟨a.mem.heap,[]⟩⟩)
      (len : (p.o a.backend q).1.length ≤ p.K)
      (fit : ∀ v ∈ (p.o a.backend q).1, bitsOK p.W v)
      (tail : Path t (a.atCall p q) u d) : Path f a u d

def Runs (c : C) (a b : Point S) :=
  ∀ t, Path p (.exec c::t) a t b

variable {p} {a b d : Point S} {f t u : List Frame} {c y : C} {cs : List C}
theorem Path.join (h : Path p f a t b) (g : Path p t b u d) : Path p f a u d := by
  induction h with
  | refl => exact g
  | internal h i j _ ih => exact .internal h i j (ih g)
  | external h i j _ ih => exact .external h i j (ih g)

theorem Path.close (h : Path p f a t b) (g : Safe p t b) : Safe p f a := by
  induction h with
  | refl => exact g
  | internal h i j _ ih => exact .internal h i j (ih g)
  | external h i j _ ih => exact .external h i j (ih g)

theorem Safe.seq (h : Safe p (.exec c::.exec y::t) a) :
    Safe p (.exec (.seq c y)::t) a := .internal rfl rfl rfl h

theorem Safe.cons (h : Safe p (.exec c::.exec (block cs)::t) a) :
    Safe p (.exec (block (c::cs))::t) a := .seq h

theorem Safe.skip (h : Safe p t a) : Safe p (.exec .skip::t) a := .internal rfl rfl rfl h

theorem Safe.yes {e : E} (v : val a.mem e = 1) (h : Safe p (.exec c::t) a) :
    Safe p (.exec (.cond e c y)::t) a :=
  .internal (by simp [step,dispatch,Point.cursor,v]) rfl rfl h

theorem Safe.no {e : E} (v : val a.mem e ≠ 1) (h : Safe p (.exec y::t) a) :
    Safe p (.exec (.cond e c y)::t) a :=
  .internal (by simp [step,dispatch,Point.cursor,v]) rfl rfl h

theorem Safe.enter {e : E} {n : ℕ} {s : String} (count : ⌊val a.mem e⌋₊ = n)
    (small : n ≤ p.K) (h : Safe p (.iter s 0 n 1 c::t) a) :
    Safe p (.exec (times s e c)::t) a :=
  .internal (by simp [times,step,dispatch,Point.cursor,count,small]) rfl rfl h

theorem Safe.tick {n i : ℕ} {s : String}
    (h : Safe p (.exec c::.iter s (i+1) n 1 c::t) (a.set s i)) :
    Safe p (.iter s i (n+1) 1 c::t) a := .internal (b:=a.set s i) rfl rfl rfl h

theorem Runs.thenDo (h : Runs p c a b) (k : Runs p y b d) : Runs p (.seq c y) a d :=
  fun t => .internal rfl rfl rfl ((h _).join (k t))

theorem Runs.cons (h : Runs p c a b) (k : Runs p (block cs) b d) :
    Runs p (block (c::cs)) a d := h.thenDo k

theorem Runs.skip : Runs p .skip a a := fun _ => .internal rfl rfl rfl .refl

theorem Runs.put {n : String} {i j k e : E} {q : ℚ} {l m o : ℕ}
    (il : ⌊val a.mem i⌋₊ = l) (jm : ⌊val a.mem j⌋₊ = m) (ko : ⌊val a.mem k⌋₊ = o)
    (v : val a.mem e = q) (ok : bitsOK p.W q) :
    Runs p (.put n i j k e) a (a.write ⟨n,l,m,o⟩ q) :=
  fun t => .internal (t:=t) (b:=a.write ⟨n,l,m,o⟩ q) (by simp [step,dispatch,Point.cursor,Point.write,il,jm,ko,v,ok]) rfl rfl .refl

theorem Runs.set {n : String} {e : E} {q : ℚ} (v : val a.mem e = q) (ok : bitsOK p.W q) :
    Runs p (Online.set n e) a (a.set n q) := Runs.put rfl rfl rfl v ok

theorem Runs.call {e : E} {port : Port} {l : List ℚ}
    (size : ⌊val a.mem e⌋₊ = l.length) (sm : l.length ≤ p.K) (msg : data a.mem l.length = l)
    (len : (p.o a.backend ⟨port,l⟩).1.length ≤ p.K)
    (fit : ∀ v ∈ (p.o a.backend ⟨port,l⟩).1, bitsOK p.W v) :
    Runs p (.call port e) a (a.atCall p ⟨port,l⟩) :=
  fun _ => .external (by simp [step,dispatch,Point.cursor,size,sm,msg]) len fit .refl

theorem Runs.loop {s : String} {e : E} {n : ℕ} {m : ℕ → Point S}
    (count : ⌊val (m 0).mem e⌋₊ = n) (small : n ≤ p.K)
    (body : ∀ i, i < n → Runs p c ((m i).set s i) (m (i+1))) :
    Runs p (times s e c) (m 0) (m n) := by
  intro t
  have go (rem i : ℕ) (eq : i+rem = n) : Path p (.iter s i rem 1 c::t) (m i) t (m n) := by
    induction rem generalizing i with
    | zero =>
      rw [Nat.add_zero] at eq
      subst i
      exact .internal rfl rfl rfl .refl
    | succ rem ih =>
      exact .internal (b:=(m i).set s i) rfl rfl rfl ((body i (by omega) _).join (ih (i+1) (by omega)))
  exact .internal (by simp [step,dispatch,times,Point.cursor,count,small]) rfl rfl (go n 0 (by simp))

end FixedPoint.Online.Proof
