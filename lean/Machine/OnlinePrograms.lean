import Machine.OnlineAccept
import Machine.OnlineUpdate
import Machine.OnlineSigned

namespace FixedPoint.Online

/-- The same closed term for all inputs. -/
def solver : C := .cond (eq (r "p") 1) Signed.program Finite.program

structure Cursor where
  current : State
  past : List Check.Exchange

def initial (K : ℕ) (x : Input) : Cursor := ⟨start K solver x,[]⟩

def replyTo (K W : ℕ) (u : Cursor) (p : Request) (t : State)
    (packet : List ℚ) : Option Cursor := do
  let s ← respond K W t packet
  return ⟨s,(p,packet)::u.past⟩

def audit (x : Input) (l : List Check.Exchange) (y : List ℚ) : Bool :=
  if x.p = 1 then l.any (Check.one x.d x.eps x.snap y)
  else l.any (Check.many x.d x.p x.eps x.snap y)

inductive Status where
  | request (p : Request) (saved : State)
  | answer (y : List ℚ)
  | stopped

def expose (x : Input) (u : Cursor) : Event → Status
  | .ask p t => .request p t
  | .result y => if audit x u.past y then .answer y else .stopped
  | _ => .stopped

/-- Two implementations of a turn. interact reads the current memory
directly. The second one emits the arithmetic instructions first. -/
def interact (K W : ℕ) (x : Input) (u : Cursor) :=
  expose x u (seek K W u.current).1

def compiled (K W : ℕ) (x : Input) (u : Cursor) :=
  expose x u (resume K W solver u.current).event

inductive Play (K W : ℕ) (x : Input) (F : (Fin x.d → ℝ) → Fin x.d → ℝ) : Cursor → Prop
  | beginAt : Play K W x F (initial K x)
  | extend {u v q t packet}
      (prev : Play K W x F u)
      (asked : interact K W x u = .request q t)
      (receive : replyTo K W u q t packet = some v)
      (map : Check.Legit F (q,packet)) : Play K W x F v

variable {K W : ℕ} {x : Input} {u : Cursor} {F : (Fin x.d → ℝ) → Fin x.d → ℝ}

theorem ask_source {p : Request} {t : State}
    (a : interact K W x u = .request p t) : (seek K W u.current).1 = .ask p t := by
  unfold interact at a
  cases e : (seek K W u.current).1 <;> rw [e,expose] at a <;> (try split at a) <;>
    first | contradiction | (cases a;rfl)

theorem play_session (d : x.inRange K W) (h : Play K W x F u) :
    (∀ r ∈ u.past, Check.Legit F r ∧ r.1.data.length ≤ K ∧ r.2.length ≤ K) ∧
    ∃ i j k, Session K W solver x u.current u.past.length i j k := by
  induction h with
  | beginAt => exact ⟨by simp [initial],0,0,0,.beginAt⟩
  | @extend u v q t r prev asked receive valid ih =>
    obtain ⟨legal,i,j,k,y⟩ := ih
    have a := ask_source asked
    obtain ⟨e,_,g,_⟩ := uniform d y
    have issued := e.trans a
    rw [issued,Ready] at g
    unfold replyTo at receive
    cases b : respond K W t r with
    | none => simp [b] at receive
    | some s =>
      simp [b] at receive
      subst v
      have l : r.length ≤ K := by unfold respond at b;split at b <;> first | contradiction | tauto
      exact ⟨List.forall_mem_cons.mpr ⟨⟨valid,g.2.2,l⟩,legal⟩,_,_,_,.receive y issued b⟩

def Reached (K W : ℕ) (x : Input) (u : Cursor) (i j k : ℕ) :=
  Session K W solver x u.current u.past.length i j k

noncomputable def budget (K : ℕ) := (poly solver).eval K

def Costs (K W : ℕ) (x : Input) (u : Cursor) :=
  let z := resume K W solver u.current
  let A := budget K
  compiled K W x u = interact K W x u ∧
  Ready K (5+A) A z.event ∧ u.past.length ≤ A ∧
  (∀ r ∈ u.past, r.1.data.length ≤ K ∧ r.2.length ≤ K) ∧
  (image (width K W A) u.current.mem).length ≤ roomCap K A * TM.span (width K W A) ∧
  ∃ i j k, Reached K W x u i j k ∧ i+z.ticks ≤ A ∧ j+z.ops ≤ A ∧
    k+z.probes ≤ A * roomCap K A

theorem controller (d : x.inRange K W) (h : Play K W x F u) : Costs K W x u := by
  obtain ⟨l,i,j,k,g⟩ := play_session d h
  obtain ⟨e,_,g',n,v,w,z,b⟩ := uniform d g
  exact ⟨congrArg (expose x u) e,g',n,fun r hr => (l r hr).2,b,i,j,k,g,v,w,z⟩

theorem answered {y : List ℚ} (h : interact K W x u = .answer y) :
    audit x u.past y := by
  unfold interact at h
  cases e : (seek K W u.current).1 <;> rw [e,expose] at h <;> (try split at h) <;>
    first | contradiction | (cases h;assumption)

end FixedPoint.Online
