import Machine.FnHalve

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

def startSeek := [set "first" 0,set "last" (r "sites"),set "jump" (r "sites"),
  times "bit" (r "depth") bisectCmd]

set_option maxHeartbeats 1500000 in
theorem seekRun (g : Probe p X B C d u₁ a) :
    let s := shape X
    let f := readVertex X C u₁
    ∃ v, Front p startSeek a v ∧ Same a v seekNames ∧ num v "first" = target f s.bits 0 := by
  intro s f
  let b := ((a.set "first" 0).set "last" s.N).set "jump" s.N
  let m := target f s.bits 0
  have start : Front p [set "first" 0,set "last" (r "sites"),set "jump" (r "sites")] a b :=
    .cons (.set rfl (fit_zero _)) (.cons (.set g.sites (g.wide le_rfl))
      (.cons (.set g.sites (g.wide le_rfl)) .nil))
  have init : Slice X C u₁ a m s.bits b := by
    have eq : 0+2^s.bits=s.N := Nat.zero_add _
    exact ⟨(((Same.refl _).set (by decide) _).set (by decide) _).set (by decide) _,
      0,eq.le,by change (0:ℚ)=↑(0:ℕ);simp,by rw [eq];rfl,rfl,rfl⟩
  have len : ⌊val b.mem (r "depth")⌋₊ = s.bits := by
    rw [reg,init.same.num _ (by decide),g.const.depth,Nat.floor_natCast];rfl
  have room : s.bits ≤ p.K := (Nat.le_of_succ_le (Tariff.Finite.fits X).search).trans g.budget.fuel
  let R (j : ℕ) := Slice X C u₁ a m (s.bits-j)
  have step (j) (lt : j<s.bits) (v : Point S) (pre : R j v) :
      ∃ y, Runs p bisectCmd (v.set "bit" j) y ∧ R (j+1) y := by
    have eq : s.bits-j=s.bits-(j+1)+1 := by omega
    unfold R at pre
    rw [eq] at pre
    exact halve g pre j
  obtain ⟨v,run,r'⟩ := iterate (s:="bit") (p:=p) (R:=R) len room init step
  unfold R at r'
  rw [Nat.sub_self] at r'
  obtain ⟨i,_,pos,_,_,id⟩ := r'.atStep
  have eq : i=m := id
  exact ⟨v,start.append (.cons run .nil),r'.same,pos.trans (congrArg Nat.cast eq)⟩

def interpolateNames := ["leftValue"] ++ seekNames ++ shared

structure Mixed (X : Data (Fin D)) (C : Span) (u : (shape X).Site) (a v : Point S) : Prop where
  same : Same a v interpolateNames
  site : num v "site" = u.i
  fraction : (num v "mix":ℝ) = u.t
  vector : ∀ k, (phiVal v (keyPos (shape X) k):ℝ) = (shape X).φI C u k

theorem mixedAt {idx arg : E} (g : Probe p X B C d u₁ a)
    (avail : Available p (scale X) (B.W 1)) (u : (shape X).Site)
    (input : val a.mem idx = u.i) (weight : (val (a.set "site" u.i).mem arg:ℝ) = u.t)
    (size : Short (B.W 8) u.t) :
    ∃ v, Runs p (Finite.interpolate idx arg) a v ∧ Mixed X C u a v := by
  have fit := Tariff.Finite.fits X
  have len : dim (shape X) ≤ p.K := by rw [dimEq];exact fit.basis.trans g.budget.fuel
  obtain ⟨v,rn,f,t,m,val⟩ := interp (t:=u) avail g.parts g.const.degree g.len len
    (g.budget.cap (by decide)) input (show val _ arg = _ from rfl) weight
    (size.up (B.mono (by decide : 8 ≤ 31))) ((phiReserve B fit.degree).trans g.budget.room)
  exact ⟨v,rn,f.more (by decide),t,(congrArg Rat.cast m).trans weight,val⟩

theorem Mixed.before {u : (shape X).Site} {z : Point S} {names : List String}
    (g : Mixed X C u a v) (f : Same z a names) (ok : ∀ s ∈ names, s ∈ interpolateNames) :
    Mixed X C u z v := ⟨(f.more ok).trans g.same,g.site,g.fraction,g.vector⟩

end FixedPoint.Online.Proof.Rational
