import Machine.FnBinPrize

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

variable {i : Fin ms.length} {s : Bool}

variable (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Ledger p P level z ms r₀' c₀ l a)
    (old : Measured (rounded P p.x.snap) (z.axis d) ((boardWidth p P level).W 0))
include h g old

variable (pick : Pick.Minimum c₀ l)
    (new : Measured (rounded P p.x.snap) ((Pick.ticket c₀ l pick).fixed_push d) ((boardWidth p P level).W 0))
include pick new

def updatedHeight := ht (r "j") (r "bin") * (1+r "prize"/2)
def saveHeight := put₂ "u" (r "j") (r "bin") updatedHeight

set_option maxHeartbeats 2000000 in
theorem payBin (f : Same a v changeKeys) (axis : num v "j" = d.val)
    (bin : num v "bin" = k)
    (c : Paying (z.axis d) ((Pick.ticket c₀ l pick).fixed_push d) d.val k v)
    (lt : k < ((Pick.ticket c₀ l pick).fixed_push d).n) :
    ∃ u, Runs p Finite.reward v u ∧ Wall v u d.val payKeys ∧
      Paying (z.axis d) ((Pick.ticket c₀ l pick).fixed_push d) d.val (k+1) u := by
  let t := Pick.ticket c₀ l pick
  let V := t.fixed_push d
  let B := boardWidth p P level
  let x := mid V k
  have sample := readMiddle (d:=d) axis bin c.edge lt
  have width : Short (B.W 2) x :=
    shortDiv (shortAdd (new.width _) (new.width _)) (litTwo _)
  obtain ⟨u,go,fr,award⟩ := binPrize h g old pick f axis sample width
  have data := c.copy fr (by decide)
  have ax := (fr.num "j" (by decide)).trans axis
  have ix := (fr.num "bin" (by decide)).trans bin
  have ht : (val u.mem updatedHeight:ℝ) = V.weight k := by
    change ((cell u "2/u" ⌊num u "j"⌋₊ ⌊num u "bin"⌋₊ * (1+num u "prize"/2):ℚ):ℝ) = _
    rw [ax,ix,Nat.floor_natCast,Nat.floor_natCast,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
      Rat.cast_one,Rat.cast_ofNat,data.after _ le_rfl lt,award];rfl
  let y := u.write ⟨"2/u",d.val,k,0⟩ (val u.mem updatedHeight)
  have save : Runs p saveHeight u y := by
    refine Runs.put ?_ ?_ rfl rfl (store (h.cap (by decide)) (new.height k) ht)
    · rw [reg,ax,Nat.floor_natCast]
    rw [reg,ix,Nat.floor_natCast]
  have wall : Wall v u d.val payKeys := (Wall.fromSame fr (by decide)).more (by decide)
  exact ⟨y,(go.append (.cons save .nil)).blockRun,wall.write (by decide) _ _,data.store _ ht⟩

end FixedPoint.Online.Proof.Rational
