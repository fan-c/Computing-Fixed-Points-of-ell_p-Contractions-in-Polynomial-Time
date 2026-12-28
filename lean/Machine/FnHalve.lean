import Machine.FnProbe

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Draft Games
variable {C : Span} {u₁ : (shape X).Key → ℝ}

def goLeft := le (r "dot") 0
def middle := lt (r "mid") (r "last")
def selectHalf := Online.C.cond goLeft (set "last" (r "mid")) (set "first" (r "mid"))
def bisectCmd := block [
  set "jump" (r "jump"/2),set "mid" (r "first"+r "jump"),
  onlyIf middle (block [Finite.valueAt (r "mid"),selectHalf])]
def seekNames := ["first","last","jump","bit","mid"] ++ evalNames
def target (f : ℕ → ℝ) (n i : ℕ) :=
  (Draft.seek (fun j => Scalar.reg (f j)) n i (i+2^n)).val

theorem targetStep (f : ℕ → ℝ) (n i : ℕ) :
    target f (n+1) i =
      if f (i+2^n) ≤ 0 then target f n i else target f n (i+2^n) := by
  have pos : i+2^n < i+2^(n+1) := by rw [pow_succ];have := Nat.two_pow_pos n;omega
  unfold target
  rw [Draft.seek];dsimp only [Scalar.branch,Scalar.reg]
  rw [if_pos pos]
  split
  · rfl
  rw [show i+2^(n+1) = i+2^n+2^n by rw [pow_succ];omega]

theorem Probe.sites (g : Probe p X B C d u₁ a) : num a "sites" = (shape X).N := by
  apply asNat;rw [g.const.sites,Shape.N,Nat.cast_pow,Nat.cast_ofNat];rfl

theorem Probe.wide (g : Probe p X B C d u₁ a) (lim : i ≤ (shape X).N) :
    bitsOK p.W (i:ℚ) := store (g.budget.cap (i:=1) (by decide))
      ((Bits.small (n:=(shape X).bits) (i:=i) lim).up (bitsLimit X B)) (Rat.cast_natCast _)

structure Slice (X : Data (Fin D)) (C : Span) (u₁ : (shape X).Key → ℝ)
    (a : Point S) (m n : ℕ) (v : Point S) : Prop where
  same : Same a v seekNames
  atStep : ∃ i : ℕ, i+2^n ≤ (shape X).N ∧ num v "first" = i ∧
    num v "last" = (i+2^n:ℕ) ∧ num v "jump" = (2^n:ℕ) ∧ target (readVertex X C u₁) n i = m

set_option maxHeartbeats 1700000 in
theorem halve (g : Probe p X B C d u₁ a) (b : Slice X C u₁ a m (n+1) v) (j : ℕ) :
    ∃ y, Runs p bisectCmd (v.set "bit" j) y ∧ Slice X C u₁ a m n y := by
  obtain ⟨i,lt,first,last,jump,goal⟩ := b.atStep
  let l := i+2^n
  have c : l+2^n=i+2^(n+1) := by unfold l;rw [pow_succ];omega
  have pos := Nat.two_pow_pos n
  have low : l ≤ (shape X).N := by omega
  let u := (v.set "bit" j).set "jump" (2^n:ℕ)
  let z := u.set "mid" l
  have f : Same a z seekNames :=
    ((b.same.set (by decide) _).set (by decide) _).set (by decide) _
  have half : val (v.set "bit" j).mem (r "jump"/2) = ↑(2^n:ℕ) := by
    change num v "jump"/2 = _
    rw [jump,pow_succ,Nat.cast_mul,Nat.cast_ofNat];ring
  have mid : val u.mem (r "first"+r "jump") = ↑l := by
    change num v "first"+↑(2^n:ℕ) = _
    rw [first,← Nat.cast_add]
  have check : val z.mem middle = 1 := by
    rw [middle,testLt]
    change ((l:ℚ):ℝ) < (num v "last":ℝ)
    rw [last,Rat.cast_natCast,Rat.cast_natCast,Nat.cast_lt];omega
  obtain ⟨y,rn,fr,dot⟩ := valueAt (idx:=r "mid") (i:=l) (g.copy f (by decide)) rfl
  have beforeCut (w : Point S) (run : Runs p selectHalf y w) :
      Runs p bisectCmd (v.set "bit" j) w :=
    (Runs.set (n:="jump") half (g.wide (i:=2^n) ((Nat.le_add_left _ _).trans low))).cons
      ((Runs.set (n:="mid") mid (g.wide low)).cons
        ((Walk.ifYes check (rn.cons (run.cons Runs.skip))).cons Runs.skip))
  have q : val y.mem goLeft = 1 ↔ readVertex X C u₁ l ≤ 0 := by
    rw [goLeft,testLe,reg,dot,show val y.mem 0 = 0 from rfl,Rat.cast_zero]
  have addr : val y.mem (r "mid") = l := fr.num _ (by decide)
  have keep := f.trans (fr.more (by decide))
  have jw : num y "jump" = (2^n:ℕ) := fr.num _ (by decide)
  rw [targetStep] at goal
  by_cases test : readVertex X C u₁ l ≤ 0
  · rw [if_pos test] at goal
    exact ⟨y.set "last" l,beforeCut _ (chooseYes (q.mpr test) (.set addr (g.wide low))),
      keep.set (by decide) _,i,low,(fr.num "first" (by decide)).trans first,rfl,jw,goal⟩
  rw [if_neg test] at goal
  have le : num y "last" = ↑(l+2^n:ℕ) := by rw [c];exact (fr.num _ (by decide)).trans last
  exact ⟨y.set "first" l,beforeCut _ (chooseNo (q.not.mpr test) (.set addr (g.wide low))),
    keep.set (by decide) _,l,c.le.trans lt,rfl,le,jw,goal⟩

end FixedPoint.Online.Proof.Rational
