import Machine.BitCoarse

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite.Machine
open RatGame RatGame.View Can EAH
open Bits (Band API Code Packed frame Short Request Queries)
variable {b : Size} {D : Band b} {R U : Ports}
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {d : State J} {w : View d} {grid : Bool}

open RatGame.Design RatGame.View.Ticket
omit [Nonempty J] in
def wideWrite {p : Profile} (h : p.marks.card+2 ≤ b.H) (u : ∀ x ∈ p.marks, Can b R 27 x)
    (v : ∀ i : Fin p.n, Can b R 86 (p.weight i.val)) :
    Block b R 92 (fun S => Stored b S p) := by
  have w := (count p).trans h
  have e := Can.ordered w u
  have n : Fintype.card (Fin p.keys.card) ≤ b.H := by simpa using w
  have g : Fintype.card (Fin p.n) ≤ b.H := by simpa using p.last.le.trans w
  have m : Fintype.card ↥p.marks ≤ b.H := by simp;omega
  have t := ((one (b:=b) (R:=R)).save.pair (Block.all m fun i => (u i i.property).save)).pair
    ((Block.all n fun i => (e i.val).save).pair (Block.all g fun i => (v i).save))
  refine (t.up (l:=92) (by decide)).weaken ?_
  rintro S _ ⟨⟨a,r⟩,k,z⟩
  refine ⟨p.last.le.trans w,fun x hx => r ⟨x,hx⟩,?_,fun i hi => z ⟨i,hi⟩⟩
  intro i
  by_cases l : i < p.keys.card
  · exact k ⟨i,l⟩
  · rwa [Profile.edge,dif_neg l]



variable [DecidableEq J] {t : w.Ticket s}
theorem counter (a : Frame b R s w) (room : P.bits+9 ≤ b.H)
    (t : w.Ticket s) (j : J) (x : ℝ) : ⌈rate J*t.reward j x⌉₊ ≤ 2^b.H := by
  have d := Problem.d_one (J:=J)
  have u := P.mu_pos
  have e := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by positivity : 0 < 16*(Fintype.card J:ℝ)^2/P.μ)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at e
  have h : 16*(Fintype.card J:ℝ)^2/P.μ ≤ 2^(b.H-9) :=
    e.trans (Bits.grow (by change P.bits ≤ _;omega))
  have z : (Fintype.card J:ℝ) ≤ 2^(b.H-9) :=
    (Bits.bitNat _).trans (Bits.grow (by have := a.fits.d;have := b.ample;omega))
  have c : 64*(Fintype.card J:ℝ)*(4/P.μ) ≤ 16*(2:ℝ)^(b.H-9) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num))
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) P.mu_pos.le
  have k := mul_le_mul_of_nonneg_left (t.reward_bound j x) (rate_pos (J:=J)).le
  apply Nat.ceil_le.mpr
  push_cast
  rw [show (2:ℝ)^b.H=2^(b.H-9)*2^9 from by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
  unfold rate at *
  linarith

def recordUpdate (room : P.bits+9 ≤ b.H) (a : Frame b R s w) (y : Chosen b R t)
    (rawBound : ∀ j, (w.axis j).marks.card + (3*(s.N+1)+1) ≤ b.H)
    (h : ∀ j, (t.fixed_push j).marks.card+2 ≤ b.H) :
    Block b R 95 (fun S => ∀ j, Stored b S (t.fixed_push j)) := by
  apply Block.all a.fits.dim
  intro j
  let I := ↥(w.axis j).marks ⊕ Option (s.Edge ⊕ (s.Edge ⊕ s.Edge))
  let raw : I → ℝ := Sum.elim Subtype.val fun k =>
    k.elim (w.m j) (Sum.elim (w.v s j) (Sum.elim (fun e => (w.C s j e).a) (fun e => (w.C s j e).b)))
  have n : Fintype.card I ≤ b.H := by
    simp only [I,Fintype.card_sum,Fintype.card_coe,Fintype.card_option,
      Scale.Edge,Fintype.card_fin]
    have := rawBound j;omega
  have data (i : I) : Can b R 27 (raw i) := by
    rcases i with i|(_|(i|i|i))
    · exact (read ((a.stored j).marks _ i.property)).up (by decide)
    · exact (a.med j).up (by decide)
    · exact (a.point j i).up (by decide)
    · exact (a.ends j i).1
    · exact (a.ends j i).2
  have e : (t.fixed_push j).marks = univ.image raw := by
    ext x
    simp [Ticket.fixed_push,View.keys,mem_image,raw,I,Sum.exists,Option.exists]
    grind
  have u (x : ℝ) (hx : x ∈ (t.fixed_push j).marks) : Can b R 27 x := by
    let i := representative raw x (e ▸ hx)
    exact i.property ▸ data i.val
  have edge := Can.ordered ((count (t.fixed_push j)).trans (h j)) u
  refine ((classifiedImage n raw data _ e).pair (wideWrite (h j) u ?_)).weaken
    (fun _ _ v => v.2)
  intro i
  have m := ((edge i.val).add (edge (i.val+1))).div two
  have v := inherited (a.stored j) (fun _ h => mem_union_left _ h) edge i
  have r : Can b R 3 (rate J) := (numeral 64 (by decide)).mul (nat _ a.fits.dim)
  have g := ((r.mul (reward a y j m)).ceil (counter a room _ _ _)).div r
  exact v.mul (one.add (g.div two))



end FixedPoint.Tariff.Finite.Machine
