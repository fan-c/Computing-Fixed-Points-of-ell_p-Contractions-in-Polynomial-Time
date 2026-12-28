import Machine.SimService

namespace FixedPoint.Online.Proof.Dialog
open Check
variable {S : Type} {p : Env S} {G : Game} {A : Memory G S} {a : Point S}
  {t : List Frame} {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ}

def more := eq (ans 0) 0
def stop := eq (ans 0) 1
def cycleBody (s : Side) (c : C) :=
  C.loop s.counter (r "limit") more c
def main (s : Side) (c : C) : List C :=
  [set s.stored 0,cycleBody s c,.guard stop]

/-- R describes the numerical records in memory after each exchange.
The last response itself is tracked separately. -/
abbrev Records (G : Game) (S : Type) := List G.M → Point S → Prop
variable {R : Records G S} {c : C}

def Waiting (p : Env S) {G : Game} (A : Memory G S) (R : Records G S)
    (F : (Fin d → ℝ) → Fin d → ℝ) (ms : List G.M) (x : G.I → ℝ) (a : Point S) :=
  R ms a ∧ Good F a ∧ Center G a.mem.reply x ∧ ms.length < G.N ∧ A.waiting ms x a.backend ∧
  G.N ≤ p.K

def Completed (A : Memory G S) (R : Records G S)
    (F : (Fin d → ℝ) → Fin d → ℝ) (a : Point S) (z : G.Cert) :=
  Good F a ∧ A.idle a.backend ∧ ∃ ms, R ms a ∧ Final G ms a.mem.reply z

/-- Intermediate proof goal for a GER body. The continuation receives the
actual service reply. This is discharged separately for the two games. -/
def Body (p : Env S) {G : Game} (A : Memory G S) (R : Records G S)
    (F : (Fin d → ℝ) → Fin d → ℝ) (c : C) :=
  ∀ {ms x a}, Waiting p A R F ms x a → ∀ t,
    (∀ m b, R (ms++[m]) b → Good F b → Reply A (ms++[m]) b.mem.reply b.backend →
      Safe p t b) →
    Safe p (.exec c::t) (a.set G.side.counter ms.length)

theorem iterate_game {ys : List C} (cap : Capacity p G) (body : Body p A R F c)
    (done : ∀ b z, Completed A R F b z → Safe p (.exec (block ys)::t) b)
    {ms : List G.M} {fuel : ℕ} (room : ms.length+fuel = p.K)
    (stored : R ms a) (ok : Good F a) (answer : Reply A ms a.mem.reply a.backend) :
    Safe p (.iter G.side.counter ms.length fuel more c::.exec (block (.guard stop::ys))::t) a := by
  have total : G.N ≤ p.K := G.steps.trans ((messages G.b).1.trans cap.wire)
  have finish {l : List G.M} {u : Point S} {z : G.Cert}
      (g : Good F u) (h : R l u) (v : Final G l u.mem.reply z) (b : A.idle u.backend) :
      Safe p (.exec (block (.guard stop::ys))::t) u := by
    refine .cons (.guard ?_ (done _ z ⟨g,b,l,h,v⟩))
    change (if part u.mem.reply 0 = 1 then (1:ℚ) else 0) = 1
    rw [if_pos v.tag]
  induction fuel generalizing ms a with
  | zero =>
    cases answer with
    | point _ n => omega
    | final h b => exact .internal rfl rfl rfl (finish ok stored h b)
  | succ fuel ih =>
    cases answer with
    | final h b =>
      have val0 : val (push a.mem ⟨G.side.counter,0,0,0⟩ ms.length) more ≠ 1 := by
        change (if part a.mem.reply 0 = 0 then (1:ℚ) else 0) ≠ 1
        simp [h.tag]
      exact .internal (by simp [Point.cursor,step,dispatch,val0]) rfl rfl (finish ok stored h b)
    | @point x v n paused =>
      have val1 : val (push a.mem ⟨G.side.counter,0,0,0⟩ ms.length) more = 1 := by
        change (if part a.mem.reply 0 = 0 then (1:ℚ) else 0) = 1
        simp [v.tag]
      refine .internal (b:=a.set G.side.counter ms.length)
        (t:=.exec c::.iter G.side.counter (ms.length+1) fuel more c::.exec (block (.guard stop::ys))::t)
        (by simp [Point.cursor,step,dispatch,val1,Point.set,Point.write]) rfl rfl
        (body ⟨stored,ok,v,n,paused,total⟩ _ ?_)
      intro m u r g y
      have k := ih (ms:=ms++[m]) (by simp;omega) r g y
      simpa only [List.length_append,List.length_singleton] using k

theorem start_game {ys : List C} (cap : Capacity p G) (body : Body p A R F c)
    (stored : R [] (a.set G.side.stored 0)) (ok : Good F a)
    (answer : Reply A [] a.mem.reply a.backend) (limit : val a.mem (r "limit") = p.K)
    (done : ∀ b z, Completed A R F b z → Safe p (.exec (block ys)::t) b) :
    Safe p (.exec (block (main G.side c ++ ys))::t) a := by
  -- Use the original block association, retaining the pending suffix.
  let u := a.set G.side.stored 0
  have n : ⌊val u.mem (r "limit")⌋₊ = p.K := by
    have e : val u.mem (r "limit") = val a.mem (r "limit") := by
      unfold u
      cases G.side <;> rfl
    rw [e,limit,Nat.floor_natCast]
  have zero : Runs p (set G.side.stored 0) a u := .set rfl (by
    simp [bitsOK,show Nat.log2 1 = 0 from rfl])
  refine Safe.firstRun (cs:=cycleBody G.side c::.guard stop::ys) zero (.cons ?_)
  have iter := iterate_game cap body done (fuel:=p.K) (Nat.zero_add _) stored ok answer
  apply Safe.internal (t:=.iter G.side.counter 0 p.K more c::.exec (block (.guard stop::ys))::t)
    (b:=u) _ rfl rfl
  · -- The final guard is a sub-block in the concrete program.
    exact iter
  · simp [cycleBody,step,dispatch,Point.cursor,n]

end FixedPoint.Online.Proof.Dialog
