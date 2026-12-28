import Machine.SimLoops

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape
open Signed (denom expand candidate)
variable {S : Type} {p : Env S} [NeZero p.x.d] {r : ℕ}
  {P : One.Input (Fin p.x.d)} {n t : ℕ} {w : Fin p.x.d → Raw}

def emitLP : List C := [
  send 0 (Online.r "col"),send 1 (Online.r "d"),
  times "a" (Online.r "col") (block [
    times "j" (Online.r "d") (send (2+(Online.r "a")*(Online.r "d")+(Online.r "j")) (at₂ "balance" (Online.r "a") (Online.r "j"))),
    send (2+(Online.r "col")*(Online.r "d")+(Online.r "a")) (at₁ "cost" (Online.r "a"))])]
def packCloud : List C := [
  set "size" 0,
  times "a" (Online.r "col") (onlyIf (lt 0 (ans (Online.r "a"))) (block [
    put "mass" (Online.r "size") (ans (Online.r "a")),
    times "j" (Online.r "d") (put₂ "old" (Online.r "size") (Online.r "j") (candidate (Online.r "a") (Online.r "j"))),
    inc "size" 1]))]
def massTest := both (lt 0 (Online.r "size")) (le (Online.r "size") ((Online.r "d")+1))
def basicLength := 2+Online.r "col"*(Online.r "d"+1)
def stage := block [denom,expand,Signed.optimize]

abbrev Layer (P : One.Input (Fin p.x.d)) (w : Fin p.x.d → Raw) (i : ℕ) :=
  Slot (plan P) (Oper (p:=p) P w) i
abbrev Order (s : Layer (p:=p) P w n) :=
  Fin (Fintype.card (CloudStep.Atoms s)) ≃ CloudStep.Atoms s

/-- Semantic register relations at two numerical cutpoints. -/
structure Layout (p : Env S) [NeZero p.x.d] (P : One.Input (Fin p.x.d)) where
  axis : ℕ → (Fin p.x.d → Raw) → Point S → Prop
  slot : ℕ → ∀ w n, Layer (p:=p) P w n → Point S → Prop
  work : ℕ → ∀ w n (s : Layer (p:=p) P w n), Order (p:=p) s → Point S → Prop

def payload (s : Layer (p:=p) P w n) (a : Point S) :=
  data a.mem (2+Fintype.card (CloudStep.Atoms s)*(p.x.d+1))

/-- Remaining numerical obligations in the signed walk. They end before
the LP call and before its support guard respectively. -/
structure LocalWalk (R : Layout p P) : Prop where
  init : ∀ t w a, Stock P w t → R.axis t w a →
    ∃ v, Runs p Signed.initCloud (a.set "epoch" t) v ∧
      R.slot t w 0 (One.Paper.start _ _) v
  sizes : ∀ t w n z a, R.slot t w n z a →
    val a.mem (Online.r "steps") = (plan P).K ∧ val a.mem (Online.r "d") = p.x.d ∧
      val a.mem (Online.r "size") = Fintype.card z.c.A
  rows : ∀ t w n z a, Stock P w t → n < (plan P).K → R.slot t w n z a →
    ∃ b c u perm, Runs p denom (a.set "stage" n) b ∧ Runs p expand b c ∧
      Front p emitLP c u ∧ R.work t w n z perm u ∧
      val u.mem (Online.r "col") = Fintype.card (CloudStep.Atoms z) ∧
      val u.mem (Online.r "d") = p.x.d ∧
      Columns (payload (p:=p) z u) perm (CloudStep.matrix z) ((plan P).prices z.c)
  compact : ∀ t w n z perm u, Stock P w t → ∀ hn : n < (plan P).K,
    R.work t w n z perm u → ∀ μ,
    let a := u.atCall p ⟨.basic,payload (p:=p) z u⟩
    ∀ h : Solution a.mem.reply perm (CloudStep.matrix z) ((plan P).prices z.c) μ,
    ∃ v, Front p packCloud a v ∧
      R.slot t w (n+1) (CloudStep.received z hn rfl (device P p.x.snap).feed.safe h) v

variable {R : Layout p P}
theorem stage_step (parts : LocalWalk R) (law : BasicLaw p.o) (size : Fits (p:=p) P r)
    (he : (p.x.eps:ℝ) = P.ε) (stock : Stock P w t) (hn : n < (plan P).K)
    {a : Point S} {z : Layer (p:=p) P w n} (start : R.slot t w n z a) :
    ∃ v, Runs p stage (a.set "stage" n) v ∧ ∃ s, R.slot t w (n+1) s v := by
  obtain ⟨b,c,u,perm,hb,hc,send,pre,col,d,packet⟩ := parts.rows t w n z a stock hn start
  have len : ⌊val u.mem basicLength⌋₊ =
      2 + Fintype.card (CloudStep.Atoms z)*(p.x.d+1) := by
    change ⌊(2:ℚ) + val u.mem (Online.r "col")*(val u.mem (Online.r "d")+1)⌋₊ = _
    rw [col,d,← Nat.cast_add_one,← Nat.cast_mul,← Nat.cast_ofNat (R:=ℚ) (n:=2),
      ← Nat.cast_add,Nat.floor_natCast]
  obtain ⟨call,μ,h⟩ := lp law size he stock hn z packet len
    (by rw [packet.length];rfl)
  obtain ⟨v,save,after⟩ := parts.compact t w n z perm u stock hn pre μ h
  let z' := CloudStep.received z hn rfl (device P p.x.snap).feed.safe h
  obtain ⟨_,dim,active⟩ := parts.sizes t w _ z' v after
  have guard : val v.mem massTest = 1 := by
    change (if (if (0:ℚ) < val v.mem (Online.r "size") then (1:ℚ) else 0) = 1 ∧
      (if val v.mem (Online.r "size") ≤ val v.mem (Online.r "d")+1 then (1:ℚ) else 0) = 1
      then (1:ℚ) else 0) = 1
    rw [dim,active]
    have l : 0 < (Fintype.card z'.c.A:ℚ) := by exact_mod_cast inhabited z'.c.μ
    have s := z'.small
    rw [Fintype.card_fin] at s
    have j : (Fintype.card z'.c.A:ℚ) ≤ (p.x.d:ℚ)+1 := by exact_mod_cast s
    simp [l,j]
  have done : Front p (emitLP ++ [.call .basic basicLength] ++ packCloud ++ [.guard massTest]) c v :=
    ((send.append (.cons call .nil)).append save).append (.cons (.guard guard) .nil)
  exact ⟨v,hb.cons (hc.cons (Runs.cons done.blockRun Runs.skip)),z',after⟩

theorem all_stages (parts : LocalWalk R) (law : BasicLaw p.o) (size : Fits (p:=p) P r)
    (he : (p.x.eps:ℝ) = P.ε) (stock : Stock P w t)
    {a : Point S} (ax : R.axis t w a) :
    ∃ u v, Runs p Signed.initCloud (a.set "epoch" t) u ∧ Runs p Signed.homotopy u v ∧
      ∃ s, R.slot t w (plan P).K s v := by
  obtain ⟨u,b,c⟩ := parts.init _ _ _ stock ax
  have count : ⌊val u.mem (Online.r "steps")⌋₊ = (plan P).K := by
    rw [(parts.sizes _ _ _ _ _ c).1,Nat.floor_natCast]
  obtain ⟨v,h,g⟩ := iterate (p:=p) (s:="stage") (c:=stage)
    (R:=fun n a => ∃ z, R.slot t w n z a) count (covers size).2.2.1 ⟨_,c⟩ (by
      rintro i hi a ⟨z,k⟩
      exact stage_step parts law size he stock hi k)
  exact ⟨u,v,b,h,g⟩

end FixedPoint.Online.Proof.Walk
