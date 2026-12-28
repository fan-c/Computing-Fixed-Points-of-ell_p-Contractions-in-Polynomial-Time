import Machine.RSLP
import Machine.RSDialog

noncomputable section
namespace FixedPoint.ServiceBridge
open Finset
open Online Online.Check Online.Proof Online.Proof.Dialog PolyOracle.LP

abbrev Ports := Saved × Saved
abbrev Query := ℕ → List ℚ → List ℚ

def Rounds {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ) (q : Query) :=
  ∀ b l, l.length = d → InCube (vector d l) →
    (q b l).length = d ∧ vector d (q b l) = One.Paper.snap b (F (vector d l))

def origin : Ports := (none,none)

def service (L : Solver) (q : Query) : Service Ports
  | (a,b), ⟨.map,n::l⟩ => (q ⌊n⌋₊ l,a,b)
  | (a,b), ⟨.map,[]⟩ => ([],a,b)
  | (a,b), ⟨.basic,l⟩ => (basic L l,a,b)
  | (_,b), ⟨.coarseOpen,l⟩ =>
    let u := openGame l
    (u.1,u.2,b)
  | (a,_), ⟨.fineOpen,l⟩ =>
    let u := openGame l
    (u.1,a,u.2)
  | (a,b), ⟨.coarseRow,l⟩ =>
    let u := turn L a l
    (u.1,u.2,b)
  | (a,b), ⟨.fineRow,l⟩ =>
    let u := turn L b l
    (u.1,a,u.2)

variable (L : Solver) (q : Query)

theorem maps {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} (r : Rounds F q) :
    MapLaw F (service L q) := by
  constructor
  · rintro ⟨a,b⟩ p n l rfl h k
    simp only [service,Nat.floor_natCast]
    exact (r n l h k).2
  rintro ⟨a,b⟩ n l h k
  simp only [service,Nat.floor_natCast]
  exact (r n l h k).1

theorem basics : BasicLaw (service L q) := by
  rintro ⟨a,b⟩ I _ d l perm v cost h k
  exact basic_ok L h k

def top (G : Game) : Memory G Ports where
  idle _ := True
  waiting ms x b := Link G ms x b.1

def nested (G : Game) (s : Saved → Prop) : Memory G Ports where
  idle b := s b.1
  waiting ms x b := s b.1 ∧ Link G ms x b.2

variable {G : Game} {ms : List G.M} {v : Packet} {b : Saved}

theorem outer_reply (a : Valid G ms v) : Reply (top G) ms v.1 (v.2,b) := by
  cases a with
  | point h r k => exact .point h r k
  | final h => exact .final h trivial

theorem inner_reply {s : Saved → Prop} (k : s b) (a : Valid G ms v) :
    Reply (nested G s) ms v.1 (b,v.2) := by
  cases a with
  | point h r t => exact .point h r ⟨k,t⟩
  | final h => exact .final h k

theorem top_ok (g : G.side = .outer) : Lawful (service L q) (top G) := by
  constructor
  · rintro ⟨a,b⟩ l _ h
    rw [g]
    exact outer_reply (b:=b) (open_ok h)
  rintro ⟨a,b⟩ ms x m l k h
  rw [g]
  exact outer_reply (b:=b) (turn_ok L k h)

theorem nested_ok (s : Saved → Prop) (g : G.side = .inner) :
    Lawful (service L q) (nested G s) := by
  constructor
  · rintro ⟨a,b⟩ l k h
    rw [g]
    exact inner_reply (s:=s) (b:=a) k (open_ok h)
  rintro ⟨a,b⟩ ms x m l ⟨t,k⟩ h
  rw [g]
  exact inner_reply (s:=s) (b:=a) t (turn_ok L k h)

end FixedPoint.ServiceBridge
