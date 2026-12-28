import Machine.FnPosterior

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

set_option maxHeartbeats 1600000 in
theorem posteriorRun (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) (win : Winning c₀ l a) (pick : Pick.Minimum c₀ l) :
    ∃ v, Front p Games.normalize a v ∧
      (val v.mem (r "nu"):ℝ) = (Pick.ticket c₀ l pick).ν ∧
      AfterChoice p P level z (Pick.ticket c₀ l pick) v := by
  let b := a.set "nu" (val a.mem (r "mu"/2))
  have start : (val a.mem (r "mu"/2):ℝ) = (rounded P p.x.snap).μ/2 := by
    change ((num a "mu"/2:ℚ):ℝ) = _
    rw [Rat.cast_div,g.const.mu];norm_num
  have init : Normalizing p P level z ms r₀' l a 0 b :=
    ⟨(Same.refl _).set (by decide) _,by rw [normalizer,partialFirst,add_zero];exact start,by simp⟩
  have cnt : ⌊val b.mem (r "numOuter")⌋₊ = ms.length := by
    rw [reg,init.same.num _ (by decide),g.book.count,Nat.floor_natCast]
  obtain ⟨v,rn,f⟩ := iterate (p:=p) (s:="a") (R:=Normalizing p P level z ms r₀' l a)
    cnt (g.size.trans h.fuel) init (fun i lt _ f => normalizeStep h g win ⟨i,lt⟩ f)
  have eq := f.nu.trans (normalizerEq g.final pick)
  exact ⟨v,.cons (setReal (s:="nu") (muSmall h) (h.cap (by decide)) start) (.cons rn .nil),
    eq,ms,r₀',c₀,l,pick,g.copy f.same (by decide),rfl,
    (f.same.num _ (by decide)).trans win.idx,eq,fun i => f.rows i i.isLt⟩

theorem selectGroup (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (g : Book p P level z ms a)
    (f : Final (boxGame p P level z) ms a.mem.reply c₀) :
    Choice (p:=p) (P:=P) z.view c₀ a (AfterChoice p P level z) := by
  obtain ⟨u,l,run,data,w,pick⟩ := searchGroups h (c₀:=c₀) (ms:=ms) (a:=a) ⟨rd,g,rfl,f⟩
  exact ⟨u,l,run,⟨fun _ => ⟨l,pick.1⟩,fun _ => w.flag⟩,fun _ => pick,posteriorRun h data w⟩

end FixedPoint.Online.Proof.Rational
