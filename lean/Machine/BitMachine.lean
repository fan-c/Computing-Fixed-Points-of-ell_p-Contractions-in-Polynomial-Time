import Machine.BitMeter

/-! A sequential tape tariff for the indexed source language. The
service reservation pays for all callbacks, including nonretained ones.
The next continuation is charged with the emitted slot identifiers. -/
noncomputable section
open Finset
namespace FixedPoint.Bits
open Tariff
variable {b : Size} {D : Band b} {A : API} {R : Ports}
  {P : Ports → Type} {n k j q l i : ℕ}

/-- A service implementation has to provide slots and the guarantee
for all its hidden callbacks. The latter does not follow from a correct
output distribution. -/
structure Device (D : Band b) (A : API) where
  ideal : Meets D A
  tape : Transport D (b.H+1) A

def Code.visit (a : Code b D A R n q l P i j)
    (z : Device D A) (r : fits R (D.W i)) (h : j ≤ 32) : Count (2*n) := by
  induction a with
  | done _ => exact ⟨0,le_rfl⟩
  | @buildBlock R i u P a cost =>
    exact tableBill (W:=D.W 32) a r (D.base _)
      (((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ
        (b.grow cost)) 2)).trans (D.table i)).trans (D.mono h))
  | external _ _ => exact ⟨_,le_rfl⟩
  | @inspect R n q m P i j p f _ _ yes no =>
    let v := if test : (memory r).get f = 1
      then yes (by simpa [Tariff.Store.valid,flag] using test) r h
      else no (fun e => test (by simp [Tariff.Store.valid,flag,e])) r h
    exact ⟨v.used+1,by have := v.bound;omega⟩
  | @bind R n q m c d e P Q i j t a f u v =>
    have g := a.output z.ideal r
    have jt := ((f (frame (D.W j)) (fun x => ⟨(r x).up (D.mono g.1)⟩)
      (g.2 _ Widen.id).some).output z.ideal (bounded _)).1
    let s := a.execute z.ideal z.tape (by omega) r (jt.trans h)
    let x := u r (jt.trans h)
    let y := v s.cells (s.keep r g.1) (s.labels r g.1) (placed _ _) h
    exact ⟨x.used+y.used,by have := x.bound;have := y.bound;omega⟩
  | reserve _ _ _ y => exact y r h
  | pad _ g y => exact (y r h).up (by omega)
  | up _ f y => exact y r (f.trans h)
  | @restart R n q m P Q i j t old small keep _ _ _ y =>
    let p := keep _ _ (Located R (D.W t)) old (small _ Widen.id).some (fun u v => ⟨u,v⟩)
    exact y _ p (placed _ _) h
  | reset _ g _ _ y => exact y r g

/-- Any allowed sequence of response requests, even if the centers
are chosen adaptively and some slots never reach the returned law. -/
theorem visits {I : Type} [Fintype I] (amount : I → ℕ)
    (bounds : ∀ t, amount t ≤ 2*k) (cap : Fintype.card I ≤ n) :
    (∑ t, amount t) + 2*n ≤ 2*(n*(k+1)) := by
  have a := (sum_le_sum (s:=univ) (fun i _ => bounds i))
  rw [sum_const,card_univ,smul_eq_mul] at a
  have := a.trans (Nat.mul_le_mul_right _ cap)
  nlinarith

/-- Amount reserved by one EAH invocation, for arbitrary actual
callback frames and the corresponding finite tapes. -/
theorem responseTime (z : Device D A)
    {I : Type} [Fintype I] {input : I → Ports} {out : I → Ports → Type}
    (body : ∀ u, Code b D A (input u) (b.H^k) q l (out u) i j)
    (r : ∀ u, fits (input u) (D.W i)) (h : j ≤ 32) (lim : Fintype.card I ≤ n) :
    (∑ u, ((body u).visit z (r u) h).used) + 2*n ≤ 2*(n*(b.H^k+1)) :=
  visits _ (fun t => ((body t).visit z (r t) h).bound) lim

/-- Each macro visit may sweep the entire serialized work region.
Padding by the total number of slots also bounds all slot addresses.
The fee includes a schoolbook Euclidean reduction, addressing and
a polynomial backend allowance on the whole serialized record. -/
def slots (b : Size) (n : ℕ) := (b.H+1)*(4*n+4)
def stride (W N : ℕ) := 16*(W+N+10)
def region (W N : ℕ) := N*stride W N + 1
def primitive (w : ℕ) := 1024*(w+1)^4
def visitFee (W N r : ℕ) :=
  let L := region W N
  64*(L+1)^3 + primitive (stride W N) + (L+2)^(r+1)

def time (b : Size) (W n r : ℕ) :=
  (2*n + b.H+4) * visitFee W (slots b n) r

theorem recordFits {N W : ℕ} {x : ℝ}
    (v : Short W x) {i : ℕ} (h : i < N) :
    ∃ q : ℚ, (q:ℝ) = x ∧ digits i + word q + 10 ≤ stride W N := by
  obtain ⟨q,e,_,_,u⟩ := encode v
  exact ⟨q,e,by unfold stride;have := address h;omega⟩

theorem allFit {I : Type} [Fintype I] {W N : ℕ} (value : I → ℝ)
    (size : ∀ i, Short W (value i)) (dim : Fintype.card I ≤ N) :
    ∃ q : I → ℚ, (∀ i, (q i:ℝ) = value i) ∧
      (∑ i, (digits ((Fintype.equivFin I i).val) + word (q i) + 10)) ≤ region W N := by
  choose q e u using fun i => recordFits (size i) ((Fintype.equivFin I i).isLt.trans_le dim)
  refine ⟨q,e,(sum_le_sum (s:=univ) (fun i _ => u i)).trans ?_⟩
  rw [sum_const,card_univ,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ dim).trans (Nat.le_succ _)

structure Ledger (b : Size) (W n r : ℕ) where
  visits : ℕ
  ticks : ℕ
  registers : ℕ
  visitLimit : visits ≤ 2*n
  limit : ticks ≤ time b W n r
  addresses : registers+2 ≤ slots b n

def tariff (a : Code b D A R n q l P i j) (z : Device D A) (r : fits R (D.W i))
    (h : j ≤ 32) (c : ℕ) : Ledger b (D.W 32) n c := by
  let v := a.visit z r h
  let m := a.execute z.ideal z.tape (by omega) r h
  refine ⟨v.used,(v.used+b.H+4)*visitFee (D.W 32) (slots b n) c,Fintype.card m.key,
    v.bound,Nat.mul_le_mul_right _ (by have := v.bound;omega),?_⟩
  have g := m.room.trans (Nat.mul_le_mul_left _ m.limit)
  unfold slots
  nlinarith

theorem storedTape (a : Code b D A R n q l P i j) (z : Device D A)
    (r : fits R (D.W i)) (h : j ≤ 32) :
    let m := a.execute z.ideal z.tape (by omega) r h
    ∃ q : m.key → ℚ, (∀ i, (q i:ℝ) = m.value i) ∧
      (∑ i, (digits ((Fintype.equivFin m.key i).val) + word (q i) + 10)) ≤
        region (D.W 32) (slots b n) := by
  intro m
  exact allFit m.value m.stored ((Nat.le_add_right _ 2).trans (tariff a z r h 0).addresses)

end FixedPoint.Bits
