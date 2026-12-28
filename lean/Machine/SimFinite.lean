import Machine.SimCondition

noncomputable section
namespace FixedPoint.Online.Proof.Games
open RatGame Dialog

structure Orders {J : Type} [Fintype J] [Nonempty J] (P : Data J) where
  rows : Fin (Inner.dim (Design.scale P).shape) ≃ Inner.Key (Design.scale P).shape
  cols : Fin (View.dim (Design.scale P)) ≃ View.Key (Design.scale P)

variable {S : Type} (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d))
  (level : ℕ) (ord : Orders (rounded P p.x.snap))

def board : Board (Design.scale (rounded P p.x.snap)) where
  size := Tariff.Finite.capacity (rounded P p.x.snap)
  D := Bits.EndFinite.band P (digits p.x) level p.x.snap
  fits := Tariff.Finite.fits (rounded P p.x.snap)
  innerOrder := ord.rows
  outerOrder := ord.cols

def bound := max (messageCap (Tariff.Finite.capacity (rounded P p.x.snap)))
  ((Bits.EndFinite.band P (digits p.x) level p.x.snap).W 32)

def Fits := bound p P level ≤ p.K ∧ bound p P level ≤ p.W

/-- Numerical lemmas to be proved about the register tables. The
records are separate from service state and service guarantees. -/
structure LocalGame where
  axes : ∀ n, Bank (Design.scale (rounded P p.x.snap)) n → Point S → Prop
  tables : ∀ n (z : Bank (Design.scale (rounded P p.x.snap)) (n+1)), Records (coarse z.view (board p P level ord)) S
  posterior : ∀ n (z : Bank (Design.scale (rounded P p.x.snap)) (n+1)), z.view.Ticket (Design.scale (rounded P p.x.snap)) → Point S → Prop
  setup : ∀ b, ∃ u v, Runs p Online.Finite.constants (seed p b) u ∧
    Runs p Online.Finite.preparePieces u v ∧ val v.mem (r "rounds") = (rounded P p.x.snap).rounds ∧
      axes _ (Bank.start (Design.scale (rounded P p.x.snap))) v
  partition : ∀ n z a, n+1 ≤ (rounded P p.x.snap).rounds → Bits.Game.Ready z → axes (n+1) z a →
    ∃ u v, Runs p Online.Finite.partitions (a.set "epoch" ((rounded P p.x.snap).rounds-(n+1):ℕ)) u ∧
      Runs p Online.Finite.coarseFeatures u v ∧ Start (p:=p) (P:=P) (tables n z) v
  rows : ∀ n z, n+1 ≤ (rounded P p.x.snap).rounds → Bits.Game.Ready z →
    OuterWork (p:=p) (P:=P) (tables n z)
  select : ∀ n z ms a c, tables n z ms a → Final (coarse z.view (board p P level ord)) ms a.mem.reply c →
    Choice (p:=p) (P:=P) z.view c a (posterior n z)
  reward : ∀ n z y a, ∀ hn : n+1 ≤ (rounded P p.x.snap).rounds, Bits.Game.Ready z → posterior n z y a →
    ∃ v, Runs p Online.Finite.update a v ∧ axes n (z.fixedAdvance hn (Design.slack (rounded P p.x.snap)) y) v

def Backend := ∀ n (z : Bank (Design.scale (rounded P p.x.snap)) (n+1)), Sessions p (P:=P) z.view (board p P level ord)

variable {p P level ord}

theorem epochs (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε) (maps : MapLaw P.F₀ p.o)
    (size : Fits p P level) (backend : Backend p P level ord)
    (parts : LocalGame p P level ord) {t : List Frame}
    (n : ℕ) (z : Bank (Design.scale (rounded P p.x.snap)) n) (hn : n ≤ (rounded P p.x.snap).rounds) (ready : Bits.Game.Ready z)
    {a : Point S} (ax : parts.axes n z a) (hist : Good P.F₀ a) :
    Safe p (.iter "epoch" ((rounded P p.x.snap).rounds-n) n 1 Online.Finite.roundBody::t) a := by
  induction n generalizing a with
  | zero => exact z.impossible.elim
  | succ n ih =>
    obtain ⟨u,v,part,feat,init⟩ := parts.partition n z a hn ready ax
    have good := feat.good maps.trueMap (part.good maps.trueMap
      (show Good P.F₀ (a.set "epoch" ((rounded P p.x.snap).rounds-(n+1):ℕ)) from hist))
    have cap : Capacity p (coarse z.view (board p P level ord)) :=
      ⟨(le_max_left _ _).trans size.1,(le_max_right _ _).trans size.2⟩
    apply Safe.tick
    apply Safe.firstRun part
    apply Safe.firstRun feat
    apply Safe.cons
    refine outer hp he maps cap (Design.enough (rounded P p.x.snap)) (backend n z) (parts.rows n z hn ready)
      init good ?_
    intro cert b ms state legal valid
    obtain ⟨y,u',test,chosen⟩ := condition (parts.select _ _ _ _ _ state valid)
    obtain ⟨v',update,after⟩ := parts.reward _ _ _ _ hn ready chosen
    have left : n ≤ (rounded P p.x.snap).rounds := Nat.le_of_succ_le hn
    have h := ih _ left (ready.next hn y) after
      (update.good maps.trueMap (test.good maps.trueMap legal))
    have idx : (rounded P p.x.snap).rounds-n=(rounded P p.x.snap).rounds-(n+1)+1 := by omega
    rw [idx] at h
    exact .firstRun test (.firstRun update (.skip h))

def simulationFinite (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε)
    (maps : MapLaw P.F₀ p.o) (size : Fits p P level) (backend : Backend p P level ord)
    (parts : LocalGame p P level ord) (b : S) : Simulation p.K p.W p.x p.o b := by
  have gt : p.x.p ≠ 1 := by
    intro e
    rw [e,Rat.cast_one] at hp
    exact (ne_of_lt P.hp) hp
  apply simulation p
  obtain ⟨u,v,k,h,count,init⟩ := parts.setup b
  have high : (rounded P p.x.snap).rounds ≤ p.K :=
    (Tariff.Finite.fits (rounded P p.x.snap)).ticks.trans
      ((messages _).1.trans ((le_max_left _ _).trans size.1))
  apply boot_finite p b gt
  apply Safe.firstRun k
  apply Safe.firstRun h
  apply Safe.cons
  apply Safe.enter _ high
  · have g := epochs hp he maps size backend parts
      (t:=[.exec (block [.guard 0])]) _ _ le_rfl (Bits.Game.ready (rounded P p.x.snap)) init
      (h.good maps.trueMap (k.good maps.trueMap (by simp [Good,seed])))
    rw [Nat.sub_self] at g
    exact g
  · rw [count,Nat.floor_natCast]

end FixedPoint.Online.Proof.Games
