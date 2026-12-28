import Machine.BitRestore

noncomputable section
open Finset
namespace FixedPoint.Tariff.Signed.Tape
open One One.Paper Can
open Bits (Band API Code Packed frame Short)
open Bits.Signed (Raw axes mode Stored spanBits pitch bump)
variable {J : Type} [Fintype J] [Nonempty J] {P : Input J} {b : Size} {D : Band b}
  {R S : Ports} {t n : ℕ} {u : Review.Mode} {w : J → Axis} {L : BasicLP}
  {a : J → Raw}

variable [DecidableEq J] (u : Review.Mode) (L : BasicLP)

def zipState : Bits.Zip (fun U => Header P U × State b a U) := by
  rintro _ _ _ ⟨v,x⟩ ⟨w,y⟩ z
  refine ⟨⟨z v.dim w.dim,
    z v.step w.step,
    z v.ratio w.ratio,
    z v.cut w.cut,
    z v.scale w.scale,
    z v.stop w.stop,
    z v.tol w.tol,
    z v.horizon w.horizon,
    z v.ticks w.ticks,
    z v.bits w.bits⟩,⟨?_,fun j => z (x.total j) (y.total j)⟩⟩
  refine ⟨?_,fun j t e => z (x.trueAxes.marks j t e) (y.trueAxes.marks j t e)⟩
  intro j
  let p := x.trueAxes.axis j
  let q := y.trueAxes.axis j
  exact ⟨p.short,fun i => z (p.atEdge i) (q.atEdge i),fun i => z (p.atRank i) (q.atRank i)⟩

def outer (f : Fits b P) (wide : seedSize P ≤ D.W 0) (head : Packed D 1 (Header P))
    (replySize : Returned b P u) (lp : BasicSize D)
    {fuel t : ℕ} {w : J → Raw} (s : Stock P w t) (e : t+fuel=rounds P)
    (h : Header P R) (data : State b w R) :
    let r := Bits.Signed.loop L (feedback P u) fuel t w s.live e
    Code b D (Services D P u L) R (fuel*b.H^42) r.q (r.n*(plan P).K)
      (fun S => ∀ j, r.x j ∈ₚ S) 1 14 := by
  induction fuel generalizing R t w with
  | zero => have := s.live.time;omega
  | succ fuel ih =>
    have firstPart : Code b D (Services D P u L) R (b.H^39)
        (charge L (feedback P u) (mode w)) (plan P).K (Screen P u L (mode w)) 1 10 := by
      have v : Code b D (Services D P u L) R (b.H^16) 0 0 (Axes b (mode w)) 1 6 :=
        (Code.build (buildMode f s data)).up (by decide)
      refine Code.pad (k:=b.H^16+b.H^38) ?_ ((Nat.le_succ _).trans (b.join 16 38))
      simpa only [Nat.zero_add] using v.bind (Q:=Screen P u L (mode w)) fun _ rs a =>
        roundRun (L:=L) f wide s head replySize lp (h.mono rs) a
    let r := Bits.Signed.loop L (feedback P u) (fuel+1) t w s.live e
    have q : charge L (feedback P u) (mode w) ≤ r.q := by
      unfold r;rw [Bits.Signed.loop];split
      · exact le_rfl
      · exact Nat.le_add_right _ _
    have k : (plan P).K ≤ r.n*(plan P).K := by
      unfold r;rw [Bits.Signed.loop];split <;> simp [Nat.succ_mul]
    let c := b.H^38+fuel*b.H^42
    have bound : b.H^39+(c+1) ≤ (fuel+1)*b.H^42 := by
      rw [Nat.succ_mul]
      unfold c
      have v : b.H^39+b.H^38+1 ≤ b.H^42 := (b.join 39 38).trans (b.grow (by decide))
      omega
    refine Code.pad (k:=b.H^39+(c+1)) ?_ bound
    change Code b _ _ _ _ r.q (r.n*(plan P).K) _ 1 14
    rw [← Nat.add_sub_of_le q,← Nat.add_sub_of_le k]
    refine firstPart.bind (c:=c+1) ?_
    intro S sub y
    refine Code.inspect y.some ?_ ?_
    · intro ok
      unfold r
      rw [Bits.Signed.loop,dif_pos ok]
      simp only [Nat.sub_self,one_mul]
      exact Code.pad ((Code.build (returnPoint f y ok)).up (by decide : 11 ≤ 14))
        ((b.grow (by decide : 5 ≤ 38)).trans (Nat.le_add_right _ _))
    · intro no
      let g := game P u L (mode w)
      have fail : g.missed := fun i => lt_of_not_ge fun e => no ⟨i,e⟩
      have st := s.after g fail
      let rest := Bits.Signed.loop L (feedback P u) fuel (t+1) _ st.live (by omega)
      unfold r
      rw [Bits.Signed.loop,dif_neg no]
      change Code b _ _ _ _ (charge L (feedback P u) (mode w)+rest.q-charge L (feedback P u) (mode w))
        ((rest.n+1)*(plan P).K-(plan P).K) (fun S => ∀ j, rest.x j ∈ₚ S) 10 14
      rw [Nat.add_sub_cancel_left,Nat.succ_mul,Nat.add_sub_cancel]
      refine Code.table (renew f (data.mono sub) s.live g y.points) ?_
      intro T bnd a
      refine Code.restart (P:=fun U => Header P U × State b (Bits.Signed.next w g.box) U)
        (t:=1) ⟨(h.mono sub).mono bnd,a⟩ ?_ zipState
        (fun _ pair => ih st (by omega) pair.1 pair.2) (by decide) (by decide)
      exact fun U y => ⟨(head U y).some,(st.current f wide U y).some⟩

def compute (P : Input J) {Z : Band (capacity P)} (wide : seedSize P ≤ Z.W 0)
    (he : Short (Z.W 0) P.ε) (h : Returned (capacity P) P u) (lp : BasicSize Z) :
    let r := Bits.Signed.solve L (feedback P u)
    Code (capacity P) Z (Services Z P u L) (Ports.one P.ε) ((capacity P).H^50)
      r.q (r.n*(plan P).K) (fun S => ∀ j, r.x j ∈ₚ S) 0 14 := by
  let b := capacity P
  have f := fits P
  have k := setup (R:=(Ports.one P.ε)) f ⟨rfl⟩
  have g := uniform (R:=(Ports.one P.ε)) f.dim
  have u₀ := (one (R:=Ports.one P.ε) (b:=b)).save
  refine Code.pad (Code.table (k.pair (g.pair u₀)) (n:=rounds P*b.H^42) ?_) ?_
  · intro S _ y
    have r : Bits.fits (Ports.one P.ε) (Z.W 0) := fun t => t.down.symm ▸ he
    have first : Stock P (fun _ => Raw.start) 0 :=
      ⟨uniformLive P,fun _ => ⟨1,Bits.Signed.first,by simp⟩,
        fun _ _ m => by simp [Raw.start,Axis.start] at m⟩
    exact outer u L f wide (Bits.setupBound k r (by decide)) h lp first (Nat.zero_add _) y.1
      ⟨y.2.1,fun _ => y.2.2⟩
  · have y : rounds P*b.H^42 ≤ b.H^43 := by
      rw [show 43=42+1 from rfl,pow_succ' b.H 42]
      exact Nat.mul_le_mul_right _ (by have := f.outer;unfold b;omega)
    exact (Nat.add_le_add_left y _).trans
      ((Nat.le_succ _).trans ((b.join 45 43).trans (b.grow (by decide))))

end FixedPoint.Tariff.Signed.Tape
