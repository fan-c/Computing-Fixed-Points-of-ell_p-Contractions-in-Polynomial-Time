import Machine.FnBracket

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

def goRight := le 0 (r "dot")
def tailCmd := Online.C.cond goRight (Finite.interpolate (r "sites"-1) 1) Finite.bracket
def headCmd := Online.C.cond goLeft (Finite.interpolate 0 0)
  (block [Finite.valueAt (r "sites"),tailCmd])
def responseCmd := [Finite.valueAt 0,headCmd]

set_option maxHeartbeats 2400000 in
theorem respond (g : Probe p X B C d u₁ a) (avail : Available p (scale X) (B.W 1)) :
    ∃ v, Front p responseCmd a v ∧ Mixed X C ((shape X).respondI C u₁).val a v := by
  let s := shape X
  let f := readVertex X C u₁
  obtain ⟨b,rn,fr,dot⟩ := valueAt (idx:=0) (i:=0) g rfl
  have init := g.copy fr (by decide)
  have left : val b.mem goLeft = 1 ↔ f 0 ≤ 0 := by
    rw [goLeft,testLe,reg,dot,show val b.mem 0 = 0 from rfl,Rat.cast_zero]
  have size := g.widths.weight
  unfold Shape.respondI at size ⊢
  generalize (shape X).cornersI C = z at size ⊢
  rcases z with ⟨_,_,_,_⟩
  dsimp only at size ⊢
  by_cases low : Shape.dot ((shape X).φ₀I C 0) u₁ ≤ 0
  · rw [dif_pos low] at size ⊢
    obtain ⟨v,go,m⟩ := mixedAt (idx:=0) (arg:=0) init avail s.first (by
      change (0:ℚ) = ↑(0:ℕ);simp) Rat.cast_zero size
    exact ⟨v,.cons rn (.cons (chooseYes (left.mpr low) go) .nil),m.before fr (by decide)⟩
  rw [dif_neg low] at size ⊢
  obtain ⟨u,run,c,value⟩ := valueAt (idx:=r "sites") init init.sites
  have right : val u.mem goRight = 1 ↔ 0 ≤ f s.N := by
    rw [goRight,testLe,reg,value,show val u.mem 0 = 0 from rfl,Rat.cast_zero]
  have now := init.copy c (by decide)
  have endAt (v : Point S) (t : s.Site) (go : Runs p tailCmd u v) (m : Mixed X C t u v) :
      ∃ y, Front p responseCmd a y ∧ Mixed X C t a y :=
    ⟨v,.cons rn (.cons (chooseNo (left.not.mpr low) (run.cons (go.cons Runs.skip))) .nil),
      m.before (fr.trans c) (by decide)⟩
  by_cases high : 0 ≤ Shape.dot ((shape X).φ₀I C (shape X).N) u₁
  · rw [dif_pos high] at size ⊢
    have last : val u.mem (r "sites"-1) = ↑s.last.i := by
      change num u "sites"-1 = ↑(s.N-1:ℕ)
      rw [now.sites,Nat.cast_sub s.N_pos,Nat.cast_one]
    obtain ⟨v,go,m⟩ := mixedAt (arg:=1) now avail s.last last Rat.cast_one size
    exact endAt v s.last (chooseYes (right.mpr high) go) m
  rw [dif_neg high] at size ⊢
  obtain ⟨v,go,m⟩ := bracketRun now avail (lt_of_not_ge low) (le_of_not_ge high) size
  exact endAt v _ (chooseNo (right.not.mpr high) go) m

end FixedPoint.Online.Proof.Rational
