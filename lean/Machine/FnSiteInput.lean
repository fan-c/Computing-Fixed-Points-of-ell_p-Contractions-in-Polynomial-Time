import Machine.FnLambda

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

variable {k₁ : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N} {d : Fin p.x.d}
  {x₁ : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ}

open Check
variable {ts : List (innerBox p P level z k₁).M}

def intervalCmd := Finite.cell (Finite.intervalL (r "j")) (Finite.intervalR (r "j"))
def readPoint := at₁ "point" (r "j")
def askCmd := block [intervalCmd,Finite.findPoint,sendPoint (r "j"+1) readPoint]
def askNames := "j" :: "1/wire" :: (cellKeys ++ findScratch)

set_option maxHeartbeats 1800000 in
theorem intervalProbe (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (hn : n+1 ≤ (rounded P p.x.snap).rounds)
    (g : Picked p P level z ms q k₁ a) (j : num a "j" = d.val)
    (reply : Center (innerBox p P level z k₁) a.mem.reply x₁) :
    let X := rounded P p.x.snap
    let C := cellAt (scale X) z.view k₁ d
    ∃ v, Runs p intervalCmd a v ∧ Same a v cellKeys ∧
      Probe p X (boardWidth p P level) C d (fun i => x₁ (d,i)) v := by
  intro X C
  let s := scale X
  have k := (g.keys d).1
  have f := g.book.base.full.1.2 d
  have left : (val a.mem (Finite.intervalL (r "j")):ℝ) = C.a := by
    change (cell a "2/fine" ⌊num a "j"⌋₊ ⌊cell a "1/chosen" ⌊num a "j"⌋₊ 0⌋₊:ℝ) = _
    rw [j,Nat.floor_natCast,k,Nat.floor_natCast]
    exact f.fine (k₁ d).castSucc
  have right : (val (a.set "ca" (val a.mem (Finite.intervalL (r "j")))).mem
      (Finite.intervalR (r "j")):ℝ) = C.b := by
    change (cell a "2/fine" ⌊num a "j"⌋₊ ⌊cell a "1/chosen" ⌊num a "j"⌋₊ 0+1⌋₊:ℝ) = _
    rw [j,Nat.floor_natCast,k,← Nat.cast_succ,Nat.floor_natCast]
    exact f.fine (k₁ d).succ
  have wide := gameSize (p:=p) P level
  have prev := measured hn rd wide d
  obtain ⟨v,go,c,sp⟩ := spanRun (C:=C) (l:=Finite.intervalL (r "j"))
    (r':=Finite.intervalR (r "j")) h g.const left right
    (fineWidth prev (z.view.valid d) (k₁ d).castSucc) (fineWidth prev (z.view.valid d) (k₁ d).succ)
  have pieces := Geometry.produced_table g.book.base.full.1.1.table sp.count
    (c.num _ (by decide)) (fun _ => ⟨c.cell "1/startOf" (by decide) _ _,c.cell "1/endOf" (by decide) _ _⟩)
  refine ⟨v,go,c,h,g.const.frame c (by decide) (by decide),
    siteSizes h wide rd k₁ d _ (fun i => reply.short (d,i)),pieces,sp,
    (c.num _ (by decide)).trans j,?_⟩
  intro k
  have eq := reply.enc ((orders X).rows.symm (d,k))
  change (Check.part a.mem.reply (1+((orders X).rows.symm (d,k)).val):ℝ) =
    x₁ ((orders X).rows ((orders X).rows.symm (d,k))) at eq
  rw [Equiv.apply_symm_apply,inner_index,← add_assoc] at eq
  rw [c.reply];exact eq

theorem sendValue (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Constants p (rounded P p.x.snap) a) (axis : num a "j" = d.val)
    (cube : (cell a "1/point" d.val 0:ℝ) ∈ Set.Icc (0:ℝ) 1)
    (narrow : Short ((boardWidth p P level).W 8) (cell a "1/point" d.val 0)) :
    let B := (rounded P p.x.snap).bits
    ∀ c, p.x.snap = c →
    Runs p (sendPoint (r "j"+1) readPoint) a
      (record a (d.val+1) (Walk.tx B c (cell a "1/point" d.val 0))) := by
  intro B c ec
  have index : ⌊val a.mem (r "j"+1)⌋₊=d.val+1 := by
    change ⌊num a "j"+1⌋₊ = _;rw [axis,← Nat.cast_succ,Nat.floor_natCast]
  have mem : val a.mem readPoint = cell a "1/point" d.val 0 := by
    change cell a "1/point" ⌊num a "j"⌋₊ 0 = _;rw [axis,Nat.floor_natCast]
  have mode := g.snap
  rw [ec] at mode
  cases c with
  | false =>
    have no : val a.mem (r "snap") ≠ 1 := by simp [reg,mode]
    exact chooseNo no (.put index rfl rfl mem (fits narrow (h.cap (by decide))))
  | true =>
    have yes : val a.mem (r "snap") = 1 := mode
    have grid : val a.mem (r "grid") = 2^B := by
      apply Rat.cast_injective (α:=ℝ);rw [reg,g.grid,Rat.cast_pow,Rat.cast_ofNat]
    have price : B ≤ p.W := (Nat.le_of_succ_le
      (Tariff.Finite.fits (rounded P p.x.snap)).bits).trans h.digit
    have ok : bitsOK p.W (nearest B (cell a "1/point" d.val 0)) := by
      apply fits _ price;rw [nearest_cast]
      have e := One.Paper.Grid.spec B cube
      exact Bits.dyadic e.1 e.2.2
    apply chooseYes yes
    apply Runs.put index rfl rfl _ ok
    rw [snap_exact grid,mem]

end FixedPoint.Online.Proof.Rational
