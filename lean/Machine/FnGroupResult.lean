import Machine.FnGroupStep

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

theorem searchGroups (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Report p P level z ms r₀' c₀ a) :
    ∃ u l, Front p Games.search a u ∧ Report p P level z ms r₀' c₀ u ∧
      Winning c₀ l u ∧ Pick.Minimum c₀ l := by
  let R := fun i u => Report p P level z ms r₀' c₀ u ∧ Leader c₀ i u
  let b := a.set "haveWinner" 0
  have f : Same a b ["haveWinner"] := (Same.refl _).set (by decide) _
  have init : R 0 b := ⟨g.copy f (by decide),.inl ⟨rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩⟩
  have cnt : ⌊val b.mem (r "hyps")⌋₊ = Fintype.card (Hyp (Fin p.x.d)) := by
    rw [reg,init.1.const.hyps,Nat.floor_natCast]
  have step i (hi : i < Fintype.card (Hyp (Fin p.x.d))) (u) (g : R i u) :
      ∃ y, Runs p groupStep (u.set "u" i) y ∧ R (i+1) y := by
    obtain ⟨l,rfl⟩ := hypAt hi
    exact inspectGroup (l:=l) h g.1 g.2
  obtain ⟨u,rn,data,win⟩ := iterate (p:=p) (s:="u") (R:=R) cnt
    ((sideCount (rounded P p.x.snap)).trans h.fuel) init step
  rcases win with ⟨_,bad⟩|⟨l,w,best⟩
  · obtain ⟨l,pos,_⟩ := (Pick.labels c₀).exists_le (fun _ => 0)
    exact (bad l (hypBound _) pos).elim
  exact ⟨u,l,.cons (.set rfl (fit_zero _)) (.cons rn .nil),data,w,w.pos,fun j => best j (hypBound j)⟩

def post (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d)) (i : Fin ms.length) :=
  massAt ms r l i / groupMass ms r l

theorem postNonneg (g : Final (boxGame p P level z) ms r₀' c₀) (l : Hyp (Fin p.x.d)) (i : Fin ms.length) :
    0 ≤ post ms r₀' l i := by
  rw [post,probIdentity g]
  refine div_nonneg ?_ ((Pick.labels c₀).pos l)
  unfold massAt;split
  · rw [g.enc];exact c₀.μ.pos _
  exact le_rfl

set_option maxHeartbeats 1500000 in
theorem postLaw (g : Final (boxGame p P level z) ms r₀' c₀) (pick : Pick.Minimum c₀ l)
    (F : ∀ k, z.view.Witness (scale (rounded P p.x.snap)) k → ℝ) :
    let t := Pick.ticket c₀ l pick
    t.μ.avg (fun i => F (t.k i) (t.t i)) =
      ∑ i : Fin ms.length, post ms r₀' l i * F (ms.get i).index (ms.get i).info := by
  intro t
  let law := subLaw c₀ l
  let val := fun m : (boxGame p P level z).M => F m.index m.info
  have support : t.μ.avg (fun i => F (t.k i) (t.t i)) =
      law.avg (fun i => val (c₀.ms i.val)) := law.sum_support (fun i => val (c₀.ms i.val))
  rw [support]
  have h := groupIdentity g l val
  have pos := pick.1
  apply mul_left_cancel₀ pos.ne'
  rw [h,mul_sum,groupAvg]
  apply sum_congr rfl
  intro i _
  rw [post,probIdentity g,← mul_assoc,mul_div_cancel₀ _ pos.ne']

end FixedPoint.Online.Proof.Rational
