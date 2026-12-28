import Machine.FnPayWidth

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

open Games Dialog
variable {ms : List (boxGame p P level z).M}
  {q : View.Key (scale (rounded P p.x.snap)) → ℝ}
  {χ : Interior (scale (rounded P p.x.snap)) → Bool}

open Check Finset
variable {c₀ : (boxGame p P level z).Cert} {l : Hyp (Fin p.x.d)}

variable {r₀' : List ℚ} {i₀ : View.Coord (scale (rounded P p.x.snap))}

open Slices
variable {d : Fin p.x.d} {e : (scale (rounded P p.x.snap)).Edge}
  {t : z.view.Ticket (scale (rounded P p.x.snap))}

open View.Ticket

theorem prizeWidth (t : z.view.Ticket (scale (rounded P p.x.snap))) (level : ℕ)
    (d : Fin p.x.d) (x : ℝ) : Short ((boardWidth p P level).W 2) (t.prize d x) := by
  let X := rounded P p.x.snap
  let B := boardWidth p P level
  let r := rate (Fin p.x.d)
  have rpos : 0 < r := rate_pos
  have size : Game.inc X ≤ B.W 1 := by
    have h := B.base 0
    have e := enlarge B 0
    change (Tariff.Finite.capacity X).H + 9 ≤ B.W (0+1)
    exact le_trans (Nat.add_le_add (B.base 0) (le_refl 9)) (le_trans (by omega) e)
  have rw₀ : Short (B.W 1) r :=
    shortMul (by simpa using shortLit (n:=64) (l:=0) B (by decide)) (shortNat B (Tariff.Finite.fits X).dim)
  have eq : Game.factor X t d x = 2*r + (⌈r*t.reward d x⌉₊:ℝ) := by
    change 2*r*(1+((⌈r*t.reward d x⌉₊:ℝ)/r)/2) = _
    field_simp
  have cap := (Game.factor_ok X t d x).2.2
  rw [eq] at cap
  have ht : Short (B.W 1) (⌈r*t.reward d x⌉₊:ℝ) := by
    apply shortInt (intN _)
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by linarith) (grow size)
  exact shortDiv ht rw₀

def sideKeys := ["c","resid","side"]
def chargeKeys := ["a","k","incidence"] ++ sideKeys
def payKeys := ["sample","other","prize","bin","2/u"] ++ chargeKeys
def changeKeys := "j" :: (payKeys ++ splitKeys ++ sumKeys)

structure Ledger (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (scale (rounded P p.x.snap)) (n+1)) (ms : List (boxGame p P level z).M)
    (r : List ℚ) (c : (boxGame p P level z).Cert) (l : Hyp (Fin p.x.d)) (a : Point S) : Prop where
  report : Report p P level z ms r c a
  win : num a "winner" = hypNum l
  nu : (num a "nu":ℝ) = normalizer ms r l ms.length
  posterior : ∀ i : Fin ms.length, (cell a "1/posterior" i.val 0:ℝ) = post ms r l i

end FixedPoint.Online.Proof.Rational
