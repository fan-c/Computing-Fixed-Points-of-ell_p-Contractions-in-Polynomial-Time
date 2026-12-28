import Machine.RSFinal

noncomputable section
namespace FixedPoint.ServiceBridge
open Finset
open Online Online.Check Online.Proof Online.Proof.Dialog PolyOracle.Provider
variable {G : Game} {P : Window G.n} {ms : List G.M} {rows : List (Row G.n)}
open PolyOracle.LP

/-- No game labels, proofs, real coordinates, or move type are needed in
the service state. Only the current rational session and slot order. -/
structure Scene (n : ℕ) where
  p : Window n
  rs : List (Row n)
  u : Proxy n

abbrev Saved := Option (Σ n : ℕ, Scene n)
abbrev Packet := List ℚ × Saved

def offer {n : ℕ} (p : Window n) (rs : List (Row n)) (v : Proxy n) : Packet :=
  (pack 0 (clip p v), some ⟨n,⟨p,rs,v⟩⟩)

def openGame (l : List ℚ) : Packet :=
  let p := window ⌊part l 0⌋₊ l
  offer p [] (beginGame p)

def send {n : ℕ} (p : Window n) (rs : List (Row n)) : PolyOracle.Provider.Answer rs → Packet
  | .ask v => offer p rs v
  | .finish w => (pack 1 w,none)

def turn (L : Solver) (s : Saved) (l : List ℚ) : Packet :=
  match s with
  | none => ([],none)
  | some ⟨n,b⟩ =>
    let r := row n l
    send b.p (b.rs++[r]) (exchange L b.p b.rs b.u r)

def Link (G : Game) (ms : List G.M) (x : G.I → ℝ) (s : Saved) :=
  ∃ (p : Window G.n) (rs : List (Row G.n)) (u : Proxy G.n),
    s = some ⟨G.n,⟨p,rs,u⟩⟩ ∧ x = asPoint G (clip p u) ∧
      Header G p ∧ Paired G rs ms ∧ Waiting p rs u

inductive Valid (G : Game) (ms : List G.M) (a : Packet) : Prop
  | point {x} (v : Center G a.1 x) (room : ms.length < G.N) (ready : Link G ms x a.2)
  | final {y} (v : Final G ms a.1 y)

theorem offer_ok {v : Proxy G.n} (h : Header G P) (a : Paired G rows ms)
    (r : Waiting P rows v) : Valid G ms (offer P rows v) := by
  refine .point (center h r) ?_ ⟨P,rows,v,rfl,rfl,h,a,r⟩
  rw [← h.cap,← a.length_eq]
  exact r.room

theorem open_ok {l : List ℚ} (h : Opening G l) : Valid G [] (openGame l) := by
  rw [openGame,h.dimension,Nat.floor_natCast]
  exact offer_ok (headers h) .nil (begin_ok (headers h).good)

theorem send_ok {a : PolyOracle.Provider.Answer rows} (h : Header G P)
    (z : Paired G rows ms) (t : conforms P a) : Valid G ms (send P rows a) := by
  cases a with
  | ask v => exact offer_ok h z t
  | finish w =>
    obtain ⟨y,g⟩ := deliver h z t
    exact .final g

theorem turn_ok (L : Solver) {x : G.I → ℝ} {s : Saved} {l : List ℚ} {m : G.M}
    (a : Link G ms x s) (h : Cut G x m l) : Valid G (ms++[m]) (turn L s l) := by
  obtain ⟨p,rs,v,rfl,rfl,b,c,d⟩ := a
  obtain ⟨g,k⟩ := cut h
  exact send_ok b (extend c g) (exchange_ok L d k)

end FixedPoint.ServiceBridge
