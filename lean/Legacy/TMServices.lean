import Legacy.TMFrames

noncomputable section
namespace FixedPoint.TM
open Bits Tariff RatGame
variable {b : Size} {D : Band b} {J : Type} [Fintype J]

def mapPort {P : Data J} {copy : Bool}
    (size : ∀ x, InCube x → ∀ j, Short b.H (P.O x j)) :
    Adapter D (Queries P copy) := by
  intro i j R p n q l c h ptr _
  cases c with
  | point x hx _ given =>
    let a := Args.all (f:=Tariff.Finite.send P copy x) (fun i => (ptr (given i)).1)
    let v := Vector.of (f:=P.O x) (fun i => (size x hx i).up (D.base 32))
    have t : Fintype.card J ≤ (b.H+1)*(1+Fintype.card J) :=
      (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact returned 0 a v (by omega) t (fun i => (size x hx i).up (D.base _))

open Tariff.Signed Tariff.Signed.Tape

def signedPort [Nonempty J] {P : One.Input J} {L : One.Paper.BasicLP} {mode : Review.Mode}
    (sizes : BasicSize D) (replySize : Returned b P mode) :
    Adapter D (Services D P mode L) := by
  intro i j R p n q l c h ptr _
  cases c with
  | @query _ I _ _ x cube given =>
    let a := Args.matrix (f:=fun i => sent P mode (x i)) (fun i j => (ptr (given i j)).1)
    let v := Vector.matrix (f:=fun i => reply P mode (x i))
      (fun i j => (replySize _ (cube i) j).up (D.base 32))
    have t : Fintype.card I*Fintype.card J ≤ (b.H+1)*(Fintype.card I*(Fintype.card J+1)) :=
      (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨exchange 1 a v (by omega) t,fun _ y i j =>
      y ⟨Ref.shift h (v.atKey (i,j)),⟨(replySize _ (cube i) j).up (D.base _)⟩⟩⟩
  | @optimum _ I _ v g hp rows cost cols dim thin =>
    let a := (Args.matrix (f:=v) (fun i j => (ptr (rows i j)).1)).add
      (Args.all (f:=g) (fun i => (ptr (cost i)).1))
    let z := L.solve v g hp
    have w := sizes v z.val cols dim z.property.2.1 z.property.1 thin
    let out := Vector.of (f:=z.val.w) (fun i => (w i).up (D.mono (show 5 ≤ 32 by decide)))
    have u : Fintype.card I ≤ invoice (Fintype.card I) (Fintype.card J) := by
      unfold invoice;omega
    have t := Nat.mul_le_mul (Nat.succ_le_succ dim) u
    rw [Nat.succ_mul,mul_comm (Fintype.card J),Nat.succ_eq_add_one] at t
    exact returned 2 a out (by omega) (by omega) (fun i => (w i).up (D.mono (by decide)))

end FixedPoint.TM
