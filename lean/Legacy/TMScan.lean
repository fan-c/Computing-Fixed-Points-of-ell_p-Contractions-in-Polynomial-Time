import Machine.TMBinary

/-! A two-symbol routing routine. With the unary controls on the
first tape it skips a bit on false and copies a bit on true. The
destination is written in reverse stack order. -/
namespace FixedPoint.TM

structure Heads where
  mask : Tape
  source : Tape
  dest : Tape

def advance : Heads → Option Heads
  | ⟨c::cs,x::xs,t⟩ => some ⟨cs,xs,if c then x::t else t⟩
  | _ => none

def route : ℕ → Heads → Option Heads
  | 0,u => some u
  | n+1,u => (advance u).bind (route n)

variable {w n i : ℕ} {s t : Tape} {q : ℚ}

theorem route_skip (h : scan i s = some t) (u d : Tape) (n : ℕ) :
    route (i+n) ⟨List.replicate i false ++ u,s,d⟩ = route n ⟨u,t,d⟩ := by
  induction i generalizing s with
  | zero => simp [scan] at h;subst s;simp
  | succ i ih =>
    cases s with
    | nil => contradiction
    | cons a s =>
      rw [List.replicate_succ,List.cons_append,Nat.succ_add,route,advance]
      exact ih h

theorem route_copy (s t d : Tape) :
    route s.length ⟨List.replicate s.length true,s++t,d⟩ = some ⟨[],t,s.reverse++d⟩ := by
  induction s generalizing d with
  | nil => simp [route]
  | cons a s ih => simp [List.replicate_succ,route,advance,ih]

theorem fetch_segment (e : fetch n s = some (i,t)) :
    ∃ b : Tape, b.length = n ∧ s = b++t ∧ ∀ r, fetch n (b++r) = some (i,r) := by
  induction n generalizing s i with
  | zero =>
    simp [fetch] at e
    exact ⟨[],rfl,by simp [e.2],fun r => by simp [fetch,← e.1]⟩
  | succ n ih =>
    cases s with
    | nil => contradiction
    | cons x s =>
      cases f : fetch n s with
      | none => simp [fetch,f] at e
      | some z =>
        rcases z with ⟨a,u⟩
        simp [fetch,f] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨b,y,g,z⟩ := ih f
        exact ⟨x::b,by simp [y],by simp [g],fun r => by simp [fetch,z]⟩

theorem parse_segment (e : parse w s = some (q,t)) :
    ∃ b : Tape, b.length = span w ∧ s = b++t ∧ parse w b = some (q,[]) := by
  cases s with
  | nil => contradiction
  | cons x s =>
    cases a : fetch (w+1) s with
    | none => simp [parse,a] at e
    | some z =>
      rcases z with ⟨n,v⟩
      cases b : fetch (w+1) v with
      | none => simp [parse,a,b] at e
      | some z =>
        rcases z with ⟨d,u⟩
        simp [parse,a,b] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨l,nl,g,f⟩ := fetch_segment a
        obtain ⟨r,nr,y,k⟩ := fetch_segment b
        have j := k []
        rw [List.append_nil] at j
        exact ⟨x::(l++r),by simp [nl,nr,span];omega,by simp [g,y],by simp [parse,f,j]⟩

def pattern (w i : ℕ) := List.replicate i false ++ List.replicate (span w) true

/-- The read charge is exactly the number of head transitions from
the left marker through the end of the requested record. -/
theorem routed (e : read w i s = some q) :
    ∃ l t : Tape, route (readCost w (.load i)) ⟨pattern w i,s,[]⟩ =
      some ⟨[],t,l.reverse⟩ ∧ parse w l = some (q,[]) := by
  cases a : scan i s with
  | none => simp [read,a] at e
  | some v =>
    cases f : parse w v with
    | none => simp [read,a,f] at e
    | some z =>
      rcases z with ⟨x,u⟩
      simp [read,a,f] at e;subst x
      obtain ⟨l,n,g,p⟩ := parse_segment f
      refine ⟨l,u,?_,p⟩
      unfold pattern readCost
      rw [route_skip a,g,← n,route_copy,List.append_nil]

end FixedPoint.TM
