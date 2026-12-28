import Machine.SimOne

/-! A chronological EAH protocol. A session is resumed by one row
only after an in-box center. The service may keep private state and
arbitrary internal LP choices. -/
namespace FixedPoint.Online.Proof.Dialog
open Check EAH RatGame
variable {S : Type} {p : Env S}

inductive Side
  | inner | outer

def Side.opening : Side → Port
  | .inner => .fineOpen
  | .outer => .coarseOpen
def Side.turn : Side → Port
  | .inner => .fineRow
  | .outer => .coarseRow
def Side.counter : Side → String
  | .inner => "inner"
  | .outer => "outer"
def Side.stored : Side → String
  | .inner => "numInner"
  | .outer => "numOuter"
def Side.input : Side → ℕ
  | .inner => 6
  | .outer => 2
def Side.row : Side → ℕ
  | .inner => 10
  | .outer => 13

structure Game where
  side : Side
  b : Tariff.Size
  D : Bits.Band b
  I : Type
  [finite : Fintype I]
  order : Fin (Fintype.card I) ≃ I
  M : Type
  B : Box I
  U : Rows I M
  fee : ℝ
  dim : Fintype.card I ≤ b.H
  steps : calls (Fintype.card I) fee ≤ b.H
  valid : ∀ i, -2 ≤ B.lo i ∧ B.lo i ≤ B.hi i ∧ B.hi i ≤ 2
  slack : 0 < fee ∧ fee ≤ 1
  nonempty : Nonempty I

attribute [instance] Game.finite
variable (G : Game)
abbrev Game.n := Fintype.card G.I
noncomputable abbrev Game.N := calls G.n G.fee
abbrev Game.Cert := Certificate G.B G.U G.fee G.N

structure Capacity (p : Env S) (G : Game) : Prop where
  wire : messageCap G.b ≤ p.K
  word : G.D.W 32 ≤ p.W

structure Opening (l : List ℚ) : Prop where
  len : l.length = 2+2*G.n
  dimension : part l 0 = G.n
  fee : (part l 1:ℝ) = G.fee
  low : ∀ i, (part l (2+i.val):ℝ) = G.B.lo (G.order i)
  high : ∀ i, (part l (2+G.n+i.val):ℝ) = G.B.hi (G.order i)
  short : Bits.Short (G.D.W G.side.input) G.fee ∧
    ∀ i, Bits.Short (G.D.W G.side.input) (G.B.lo i) ∧ Bits.Short (G.D.W G.side.input) (G.B.hi i)

structure Cut (x : G.I → ℝ) (m : G.M) (l : List ℚ) : Prop where
  len : l.length = G.n+1
  intercept : (part l 0:ℝ) = G.U.c m
  slope : ∀ i, (part l (1+i.val):ℝ) = G.U.g m (G.order i)
  ger : G.U.u m x ≤ 0
  short : Bits.Short (G.D.W G.side.row) (G.U.c m) ∧
    ∀ i, Bits.Short (G.D.W G.side.row) (G.U.g m i)

structure Center (l : List ℚ) (x : G.I → ℝ) : Prop where
  len : l.length = G.n+1
  tag : part l 0 = 0
  enc : ∀ i, (part l (1+i.val):ℝ) = x (G.order i)
  inside : G.B.inside x
  short : ∀ i, Bits.Short (G.D.W (G.side.input+1)) (x i)

/-- Masses refer to the rows actually sent, in chronological order.
Unsent columns of the mathematical certificate have zero mass. -/
structure Final (ms : List G.M) (l : List ℚ) (z : G.Cert) : Prop where
  num : ms.length ≤ G.N
  len : l.length = ms.length+1
  tag : part l 0 = 1
  enc : ∀ i : Fin ms.length, (part l (1+i.val):ℝ) = z.μ.w (i.castLE num)
  ids : ∀ i : Fin ms.length, z.ms (i.castLE num) = ms.get i
  pad : ∀ i, ms.length ≤ i.val → z.μ.w i = 0
  short : ∀ i, Bits.Short (G.D.W (G.side.row+1)) (z.μ.w i)

/-- A paused outer session survives an inner session. A paused inner
session survives a map call. -/
structure Memory (G : Game) (S : Type) where
  idle : S → Prop
  waiting : List G.M → (G.I → ℝ) → S → Prop

variable {G}
inductive Reply (A : Memory G S) (ms : List G.M) (l : List ℚ) (b : S) : Prop
  | point {x} (v : Center G l x) (room : ms.length < G.N)
      (ready : A.waiting ms x b) : Reply A ms l b
  | final {z} (v : Final G ms l z) (clear : A.idle b) : Reply A ms l b

structure Lawful (o : Service S) (A : Memory G S) : Prop where
  openBox : ∀ {b l}, A.idle b → Opening G l →
    let a := o b ⟨G.side.opening,l⟩
    Reply A [] a.1 a.2
  sendRow : ∀ {b ms x m l}, A.waiting ms x b → Cut G x m l →
    let a := o b ⟨G.side.turn,l⟩
    Reply A (ms++[m]) a.1 a.2

variable {A : Memory G S} {ms : List G.M} {l : List ℚ} {b : S}

theorem boundedWords {k : ℕ} {tag : ℚ} {n : ℕ} (h : l.length = n+1)
    (v : part l 0 = tag) (small : bitsOK p.W tag) (w : k ≤ p.W)
    (words : ∀ i : Fin n, Bits.Short k (part l (1+i.val))) :
    ∀ y ∈ l, bitsOK p.W y := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
  have e : part l i = l[i] := by simp [part,List.getElem?_eq_getElem hi]
  rw [← e]
  cases i with
  | zero => rw [v];exact small
  | succ i =>
    have g := words ⟨i,by omega⟩
    simp only [Nat.add_comm 1] at g
    exact fits g w

theorem Reply.bounded (h : Reply A ms l b) (c : Capacity p G) :
    l.length ≤ p.K ∧ ∀ y ∈ l, bitsOK p.W y := by
  have sm := (messages G.b).2.trans c.wire
  have i : G.side.input+1 ≤ 32 := by cases G.side <;> decide
  have j : G.side.row+1 ≤ 32 := by cases G.side <;> decide
  cases h with
  | point v _ _ =>
    have dim : G.n ≤ G.b.H := G.dim
    refine ⟨v.len.le.trans (by omega),boundedWords (p:=p) v.len v.tag
      (by simp [bitsOK,show Nat.log2 1 = 0 from rfl]) ((G.D.mono i).trans c.word) ?_⟩
    intro a
    rw [v.enc]
    exact v.short _
  | final v _ =>
    have dim := v.num.trans G.steps
    refine ⟨v.len.le.trans (by omega),boundedWords (p:=p) v.len v.tag
      (by norm_num [bitsOK,show Nat.log2 1 = 0 from rfl]) ((G.D.mono j).trans c.word) ?_⟩
    intro a
    rw [v.enc]
    exact v.short _

end FixedPoint.Online.Proof.Dialog
