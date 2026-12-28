import Machine.BitRebase

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite.Machine
open RatGame RatGame.View Can EAH
open Bits (Band API Code Packed frame Short Request Queries)
variable {b : Size} {D : Band b} {R U : Ports}
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {d : State J} {w : View d} {grid : Bool}

open RatGame.Design
variable [DecidableEq J] (O : Engine)

def zipBank : Bits.Zip (fun Y => Frame b Y s w) := by
  intro _ _ _ x y z
  have a := x.head
  have c := y.head
  refine ⟨x.fits,⟨z a.p c.p,
    z a.acc c.acc,
    z a.discount c.discount,
    z a.margin c.margin,
    z a.fee c.fee,
    z a.tol c.tol,
    z a.rad c.rad,
    z a.near c.near,
    z a.mesh c.mesh,
    z a.bits c.bits,
    z a.count c.count,
    z a.degree c.degree,
    z a.tags c.tags,
    z a.horizon c.horizon,
    z a.precision c.precision,
    z a.levels c.levels,a.order⟩,?_⟩
  intro j
  let p := x.stored j
  let q := y.stored j
  exact ⟨p.size,fun u e => z (p.marks u e) (q.marks u e),
    fun i => z (p.edges i) (q.edges i),fun i e => z (p.weights i e) (q.weights i e)⟩

def drive (hd : Packed D 1 (Header (scale P))) (wide : Bits.Game.size P ≤ D.W 1)
    (room : P.bits+9 ≤ b.H) (n : ℕ) (hn : n ≤ P.rounds)
    (v : Bank (scale P) n) (ready : Bits.Game.Ready v) (a : Frame b R (scale P) v.view) :
    Code b D (Coarse D P grid O) R (n*b.H^97) (n*Drive.queries (scale P)) (n*Drive.programs (scale P))
      (target (Drive.fixedLoop (scale P) (slack P) (enough P) O n hn v).val) 1 18 := by
  induction n generalizing R with
  | zero => exact v.impossible.elim
  | succ n ih =>
    have game := coarseGame (D:=D) (grid:=grid) O a (enough P)
    conv => arg 6; rw [Nat.succ_mul,add_comm]
    conv => arg 7; rw [Nat.succ_mul,add_comm]
    refine Code.pad (game.bind (c:=b.H^91+(b.H^95+n*b.H^97)) ?_) ?_
    case refine_2 =>
      rw [Nat.succ_mul]
      have u : b.H^91+b.H^95+1 ≤ b.H^96 := b.join 91 95
      have y : b.H^87+b.H^96+1 ≤ b.H^97 := b.join 87 96
      omega
    intro S rs cert
    rw [Drive.fixedLoop]
    generalize (v.view.play (scale P) (enough P) O).val = ans at cert ⊢
    cases ans with
    | inl x =>
      exact ((Code.up (Code.done (i:=14) (P:=target x) fun _ f j => f (cert j)) (by decide : 14 ≤ 18)).pad (Nat.zero_le _)).reserve (Nat.zero_le _) (Nat.zero_le _)
    | inr z =>
      let t := v.view.select (scale P) z
      let next := v.fixedAdvance hn (slack P) t
      change Code b D _ _ _ _ _ (target (Drive.fixedLoop (scale P) (slack P) (enough P) O n (by omega) next).val) 14 18
      refine Code.table (condition (a.mono rs) z cert) ?_
      intro T st chosen
      have g := a.mono (rs.trans st)
      have h (j) : (t.fixed_push j).marks.card+2 ≤ b.H := by
        have v : (t.fixed_push j).marks.card ≤ (P.rounds-n)*(3*((scale P).N+1)+1) := next.size j
        exact (Nat.add_le_add_right (v.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) _).trans
          a.fits.knots
      have raw (j) : (v.view.axis j).marks.card + (3*((scale P).N+1)+1) ≤ b.H := by
        have m := Nat.add_le_add_right (v.size j) (3*((scale P).N+1)+1)
        rw [← Nat.succ_mul,show (P.rounds-(n+1)).succ=P.rounds-n by omega] at m
        exact m.trans ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (by have := a.fits.knots;omega))
      refine Code.table (recordUpdate room g chosen raw h) ?_
      intro U tu bank
      have u := ready.next hn t
      exact Code.restart (P:=fun Y => Frame b Y (scale P) next.view)
        ⟨a.fits,g.head.mono tu,bank⟩ (Bits.Game.restart u wide hd a.fits) zipBank
        (fun _ f => ih (by omega) next u f) (by decide) (by decide)

def compute (P : Data J) {Z : Band (capacity P)} (wide : Bits.Game.size P ≤ Z.W 0)
    (hp : Short (Z.W 0) P.p) (he : Short (Z.W 0) P.ε) :
    let s := Design.scale P
    Code (capacity P) Z (Coarse Z P grid O) (Ports.pair P.p P.ε) ((capacity P).H^100)
      (P.rounds*Drive.queries s) (P.rounds*Drive.programs s) (target (Design.fixedRun P O).val) 0 18 := by
  intro s
  let b := capacity P
  let src : Ports := (Ports.pair P.p P.ε)
  have f : Fits b s := fits P
  have a := setup (R:=src) P (.inl ⟨rfl⟩) (.inr ⟨rfl⟩)
  have z : Block b src 90 (fun S => Stored b S Profile.initial) :=
    Block.up (k:=89) (write (p:=Profile.initial) (by simp [Profile.initial];have := b.ample;omega)
      (fun x h => by simp [Profile.initial] at h) (fun _ => one.up (by decide))) (by decide)
  have g := a.pair (Block.all f.dim fun _ : J => z)
  refine Code.pad (Code.table g (n:=P.rounds*b.H^97) ?_) ?_
  · intro S _ h
    have room : P.bits+9 ≤ (capacity P).H :=
      below ((oracle_bits P).up P.lift_base).succ.succ.succ.succ.succ.succ.succ.succ.succ (by decide)
    have r : Bits.fits src (Z.W 0) := by
      intro x t
      rcases t with ⟨h⟩|⟨h⟩
      · rwa [h.down]
      · rwa [h.down]
    exact drive O (Bits.setupBound a r (by decide)) (wide.trans (Z.mono (by decide))) room
      _ le_rfl (Bank.start s) (Bits.Game.ready P) ⟨f,h.1,h.2⟩
  · have u : P.rounds*b.H^97 ≤ b.H^98 := by
      rw [show 98=97+1 from rfl,pow_succ' b.H 97]
      exact Nat.mul_le_mul_right _ f.ticks
    exact (Nat.add_le_add_left u _).trans
      ((Nat.le_succ _).trans ((b.join 93 98).trans (b.grow (by decide))))

end FixedPoint.Tariff.Finite.Machine
