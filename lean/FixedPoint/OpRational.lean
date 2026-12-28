import FixedPoint.OpDriver
import FixedPoint.OpSigned

noncomputable section
open Finset
namespace FixedPoint.Tariff

open One.Paper RatGame
variable {b : Size} {R : Ports} {n q l : ℕ} {P : Ports → Type} {A : Service}

abbrev Rational (R : Ports) := ∀ {x}, R x → x ∈ Q

def allQ : Ports := fun x => PLift (x ∈ Q)
def injectQ {R : Ports} (a : Rational R) : R ⊑ₚ allQ := fun t => ⟨a t⟩
theorem allQ_ok : Rational allQ := fun t => t.down

theorem Steps.rational {x : ℝ} (a : Steps b R x n) (r : Rational R) : x ∈ Q := by
  induction a with
  | load h => exact r h
  | digit | index => simp
  | rounding _ up h _ => rw [(Binary.run_ok up _ _ h).1];simp
  | binary op _ _ u v =>
    cases op <;> simp only [Bin.act,max_def,min_def] <;>
      first | exact indicator _ | split <;> assumption | rational_data
  | branch _ _ _ _ y z => exact Classical.byCases y z
  | pad _ _ h => exact h
  | sum _ _ _ _ h => exact Q.sum_mem h
  | power _ _ h => exact Q.pow_mem h _
  | raised _ _ h _ => exact Q.pow_mem h _

theorem Batch.rational (a : Batch b R n P) (r : Rational R) : Nonempty (P allQ) := by
  induction a with
  | scalar h => exact ⟨⟨h.rational r⟩⟩
  | both _ _ u v => exact ⟨u.some,v.some⟩
  | many _ h => exact ⟨fun i => (h i).some⟩
  | weaken _ f v => exact ⟨f allQ (injectQ r) v.some⟩
  | pad _ _ h => exact h

def Preserves (A : Service) := ∀ {R p n q l}, A R p n q l → Rational R → Nonempty (p allQ)

theorem Run.rational (g : Run b A R n q l P) (o : Preserves A) (r : Rational R) :
    ∃ S, Nonempty (R ⊑ₚ S) ∧ Rational S ∧ Nonempty (P S) := by
  induction g with
  | done p => exact ⟨_,⟨Widen.id⟩,r,⟨p⟩⟩
  | inspect _ _ _ y z => exact Classical.byCases (fun h => y h r) (fun h => z h r)
  | table t _ ih =>
    obtain ⟨S,⟨h⟩,x,y⟩ := ih allQ (injectQ r) (t.rational r).some allQ_ok
    exact ⟨S,⟨fun i => h (injectQ r i)⟩,x,y⟩
  | call t _ ih =>
    obtain ⟨S,⟨h⟩,x,y⟩ := ih allQ (injectQ r) (o t r).some allQ_ok
    exact ⟨S,⟨fun i => h (injectQ r i)⟩,x,y⟩
  | reserve _ _ _ h | pad _ _ h => exact h r

theorem Run.full (g : Run b A allQ n q l P) (o : Preserves A) : Nonempty (P allQ) := by
  generalize e : allQ = r at g
  induction g with
  | done p => subst e;exact ⟨p⟩
  | inspect _ _ _ y z => exact Classical.byCases (fun h => y h e) (fun h => z h e)
  | table t _ ih => subst e; exact ih allQ Widen.id (t.rational allQ_ok).some rfl
  | call t _ ih => subst e; exact ih allQ Widen.id (o t allQ_ok).some rfl
  | reserve _ _ _ h | pad _ _ h => exact h e

variable {J : Type} [Fintype J] [Nonempty J]
namespace Signed

theorem rational (P : One.Input J) (u : Review.Mode) (L : BasicLP)
    (d : u = .exact → ∀ x, InCube x → (∀ j, x j ∈ Q) → ∀ j, P.F x j ∈ Q) :
    Preserves (External P u L) := by
  intro R p n q l e r
  cases e with
  | query x cube known =>
    refine ⟨fun i j => ⟨?_⟩⟩
    cases u with
    | exact => exact d rfl (x i) (cube i) (fun k => r (known i k)) j
    | grid g =>
      let z := if g then One.Paper.snap (plan P).bits (x i) else x i
      have hz : InCube z := by
        unfold z;split
        · exact snap_cube (cube i) _
        · exact cube i
      obtain ⟨m,h⟩ := (Grid.spec (plan P).bits (P.cube z hz j)).2.2
      change Grid.round (plan P).bits (P.F z j) ∈ Q
      rw [h];rational_data
  | optimum v c h rows cost =>
    exact ⟨fun i => ⟨L.always_preserves v c h (fun i j => r (rows i j)) (fun i => r (cost i)) i⟩⟩

end Signed
namespace Finite

omit [Nonempty J] in
theorem replyLaw {D : Data J} (grid : Bool) (d : RationalData D) : Preserves (Query D grid) := by
  intro R p n q l e r
  cases e with
  | point x hx u _ => exact ⟨fun i => ⟨d.reply x hx (fun j => r (u j)) i⟩⟩

theorem lift {O : Engine} (o : O.rational) (e : Level) (z : Preserves A) :
    Preserves (Games b A O e) := by
  intro R p n q l t r
  cases t with
  | @invoke I M H _ _ _ _ B U η q l f c d m k valid ger hd hm hη hi box finish keep _ tol corners body =>
    suffices h : Pass (fun x => Nonempty (finish x allQ)) (fun a => Nonempty (record U keep a allQ))
        (O.play e valid ger hd hm hη hi box).val by
      generalize (O.play e valid ger hd hm hη hi box).val = u at h ⊢
      cases u with
      | inl _ => exact h
      | inr _ => exact ⟨⟨fun i => ⟨h.1 i⟩,fun i => (h.2 i).some⟩⟩
    apply o e valid ger hd hm hη hi box (fun x => Nonempty (finish x allQ)) (fun a => Nonempty (record U keep a allQ))
      (r tol) (fun j => ⟨r (corners j).1,r (corners j).2⟩)
    intro x hx u
    have v := (body allQ (injectQ r) x hx (fun i => ⟨u i⟩)).full z
    generalize (ger x hx).val = y at v ⊢
    cases y with
    | inl x => exact v
    | inr a => exact ⟨v,v.some.2.1.down,fun i => (v.some.2.2 i).down⟩

omit [Nonempty J] in
theorem rational {D : Data J} {O : Engine} (d : RationalData D) (o : O.rational) (grid : Bool) :
    Preserves (Coarse b D grid O) :=
  lift o .coarse (lift o .fine (replyLaw grid d))

end Finite
end FixedPoint.Tariff
