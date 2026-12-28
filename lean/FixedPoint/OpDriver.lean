import FixedPoint.OpUpdate
import FixedPoint.OpSetup

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

variable [DecidableEq J] {grid : Bool} (O : Engine)

def drive (small : Budget s) (ok : Enough s) (n : ℕ) (hn : n ≤ P.rounds)
    (v : Bank s n) (a : Frame b R s v.view) :
    Run b (Coarse b P grid O) R (n*b.H^94) (n*Drive.queries s) (n*Drive.programs s)
      (target (Drive.loop s small ok O n hn v).val) := by
  induction n generalizing R with
  | zero => exact v.impossible.elim
  | succ n ih =>
    have game := coarseGame (grid:=grid) O a ok
    conv => arg 5; rw [Nat.succ_mul,add_comm]
    conv => arg 6; rw [Nat.succ_mul,add_comm]
    refine Run.pad (game.bind (c:=b.H^91+(b.H^92+n*b.H^94)) ?_) ?_
    case refine_2 =>
      rw [Nat.succ_mul]
      have u : b.H^91+b.H^92+1 ≤ b.H^93 := b.join 91 92
      have y : b.H^87+b.H^93+1 ≤ b.H^94 := b.join 87 93
      omega
    intro S rs cert
    rw [Drive.loop]
    generalize (v.view.play s ok O).val = ans at cert ⊢
    cases ans with
    | inl x =>
      exact ((Run.done cert).pad (Nat.zero_le _)).reserve (Nat.zero_le _) (Nat.zero_le _)
    | inr z =>
      let t := v.view.select s z
      let next := v.advance hn small t
      change Run b _ _ _ _ _ (target (Drive.loop s small ok O n (by omega) next).val)
      refine Run.table (condition (a.mono rs) z cert) ?_
      intro T st chosen
      have g := a.mono (rs.trans st)
      have h (j) : (t.push j).marks.card+2 ≤ b.H := by
        have v : (t.push j).marks.card ≤ (P.rounds-n)*(3*(s.N+1)+1) := next.size j
        exact (Nat.add_le_add_right (v.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) _).trans
          a.fits.knots
      have raw (j) : (v.view.axis j).marks.card + (3*(s.N+1)+1) ≤ b.H := by
        have m := Nat.add_le_add_right (v.size j) (3*(s.N+1)+1)
        rw [← Nat.succ_mul,show (P.rounds-(n+1)).succ=P.rounds-n by omega] at m
        exact m.trans ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (by have := a.fits.knots;omega))
      refine Run.table (update g chosen raw h) ?_
      intro U tu bank
      exact ih (by omega) next ⟨a.fits,g.head.mono tu,bank⟩

def compute (P : Data J) :
    let s := Design.scale P
    Run (capacity P) (Coarse (capacity P) P grid O) (Ports.pair P.p P.ε) ((capacity P).H^97)
      (P.rounds*Drive.queries s) (P.rounds*Drive.programs s) (target (Design.run P O).val) := by
  intro s
  let b := capacity P
  let src : Ports := (Ports.pair P.p P.ε)
  have f : Fits b s := fits P
  have a := setup (R:=src) P (.inl ⟨rfl⟩) (.inr ⟨rfl⟩)
  have z : Block b src 90 (fun S => Stored b S Profile.initial) :=
    Block.up (k:=89) (write (p:=Profile.initial) (by simp [Profile.initial];have := b.ample;omega)
      (fun x h => by simp [Profile.initial] at h) (fun _ => one.up (by decide))) (by decide)
  have g := a.pair (Block.all f.dim fun _ : J => z)
  refine Run.pad (Run.table g (n:=P.rounds*b.H^94) ?_) ?_
  · intro S _ h
    exact drive O (Design.budget P) (Design.enough P) _ le_rfl (Bank.start s) ⟨f,h.1,h.2⟩
  · have u : P.rounds*b.H^94 ≤ b.H^95 := by
      rw [show 95=94+1 from rfl,pow_succ' b.H 94]
      exact Nat.mul_le_mul_right _ f.ticks
    exact (Nat.add_le_add_left u _).trans
      ((Nat.le_succ _).trans ((b.join 93 95).trans (b.grow (by decide))))

theorem operational (P : Data J) (grid : Bool) :
    let s := Design.scale P
    let z := Design.run P O
    let a := Drive.sizes z.log
    Nonempty (Run (capacity P) (Coarse (capacity P) P grid O) (Ports.pair P.p P.ε) ((capacity P).H^97)
      (P.rounds*Drive.queries s) (P.rounds*Drive.programs s) (target z.val)) ∧
    InCube z.val.val ∧ dp P.p (P.F₀ z.val.val) z.val.val ≤ P.ε ∧
    ((capacity P).H^97:ℝ) ≤ P.bound (401*97) ∧
    a.queries ≤ P.rounds*Drive.queries s ∧ a.programs ≤ P.rounds*Drive.programs s ∧
    ((P.rounds*Drive.queries s:ℕ):ℝ) ≤ P.bound 742 ∧
    ((P.rounds*Drive.programs s:ℕ):ℝ) ≤ P.bound 744 ∧
    a.fits (Drive.cols s) (Drive.rows s) ∧
    (Drive.cols s:ℝ) ≤ P.bound 368 ∧ (Drive.rows s:ℝ) ≤ P.bound 369 := by
  intro s z a
  obtain ⟨x,h,q,l,c⟩ := Drive.verified s (Design.budget P) (Design.enough P) O
  obtain ⟨d,e,f,g⟩ := Design.resources P
  exact ⟨⟨compute O P⟩,x,h,limit P 97,q,l,P.to_paper d,P.to_paper e,c,P.to_paper f,P.to_paper g⟩

end FixedPoint.Tariff.Finite
