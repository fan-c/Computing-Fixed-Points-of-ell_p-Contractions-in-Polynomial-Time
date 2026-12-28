import Machine.BitCells

noncomputable section
open Finset
namespace FixedPoint.Bits
open Tariff RatGame EAH Tariff.Finite

variable {b : Size} {D : Band b} {A : API} {O : Engine} {e : Level}
  {J : Type} [Fintype J] [Nonempty J]

def queryTape {P : Data J} {copy : Bool}
    (h : ∀ x, InCube x → ∀ j, Short b.H (P.O x j)) :
    Transport D (b.H+1) (Queries P copy) := by
  intro i j R p n q l c _ _
  cases c with
  | point x hx _ _ =>
    refine ⟨J,P.O x,1+Fintype.card J,le_rfl,?_,
      fun u => (h x hx u).up (D.base _),fun _ _ out u => out u ((h x hx u).up (D.base _))⟩
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))

def signedTape {P : One.Input J} {L : One.Paper.BasicLP} {mode : Review.Mode}
    (sizes : Tariff.Signed.Tape.BasicSize D) (h : Tariff.Signed.Tape.Returned b P mode) :
    Transport D (b.H+1) (Tariff.Signed.Tape.Services D P mode L) := by
  intro i j R p n q l c _ _
  cases c with
  | @query _ I _ _ x cube _ =>
    refine ⟨I × J,fun z => Tariff.Signed.reply P mode (x z.1) z.2,
      Fintype.card I*(Fintype.card J+1),le_rfl,?_,
      fun z => (h _ (cube z.1) z.2).up (D.base _),
      fun _ _ out i j => out (i,j) ((h _ (cube i) j).up (D.base _))⟩
    rw [Fintype.card_prod]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_mul_of_pos_left _ (by omega))
  | @optimum _ I _ v g hp _ _ cols dim thin =>
    let z := L.solve v g hp
    have w := sizes v z.val cols dim z.property.2.1 z.property.1 thin
    refine ⟨I,z.val.w,Tariff.Signed.invoice (Fintype.card I) (Fintype.card J),le_rfl,?_,
      fun i => (w i).up (D.mono (by decide)),fun _ _ out i => out i ((w i).up (D.mono (by decide)))⟩
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    unfold Tariff.Signed.invoice;omega

/-- The supplied response cache, one slot per padded row, plus the
submitted center and mass. Repeated rows can alias the saved callback.
No repeated calls are added to the logical EAH ledger. -/
def cache (backend : Distribution D O) (base : Meets D A) (sub : Transport D (b.H+1) A) :
    Transport D (b.H+1) (Request D A O e) := by
  intro i j R p n q l cmd r peak
  cases cmd with
  | @invoke I M H _ _ _ R B U η q l f c d m k i j levels dim budget valid ger hd hm hη hi box
        finish keep move tol corners body =>
    have rows (x) (hx) (sx : ∀ k, Short (D.W (i+1)) (x k)) :
        Packed D j (responseData U finish keep x (ger x hx).val) :=
      ((body (frame (D.W (i+1))) (fun p => ⟨(r p).up (D.mono (Nat.le_succ _))⟩) x hx
        (fun k => ⟨sx k⟩)).output base (bounded _)).2
    have h := backend.deliver e valid ger hd hm hη hi box i j levels dim budget (r tol)
      (fun u => ⟨r (corners u).1,r (corners u).2⟩) (by
        intro x hx sx z hz
        have a := rows x hx sx
        rw [hz] at a
        obtain ⟨a⟩ := a _ Widen.id
        exact ⟨a.2.1.down,fun u => (a.2.2 u).down⟩)
    let N := calls (Fintype.card I) η
    have saved (t) (origin : Origin (D.W (i+1)) ger t) :
        ∃ a : Segment D (b.H+1) R (Sum.elim finish (record U keep) t)
          (b.H^k+1) (j+1), Fintype.card a.key ≤ b.H+(b.H+1)*b.H^k := by
      obtain ⟨x,hx,sx,rfl⟩ := origin
      have ctx : fits (extend R x) (D.W (i+1)) := by
        rintro u (p|⟨k,rfl⟩)
        · exact (r p).up (D.mono (Nat.le_succ _))
        · exact sx k
      let a := (body (extend R x) (fun p => .inl p) x hx (fun t => .inr ⟨t,rfl⟩)).execute
        base sub (by omega) ctx (by omega)
      refine ⟨⟨I ⊕ a.key,Sum.elim x a.value,b.H^k+1,le_rfl,?_,?_,?_⟩,?_⟩
      · rw [Fintype.card_sum,mul_add,mul_one]
        have u := a.room.trans (Nat.mul_le_mul_left _ a.limit)
        omega
      · rintro (p|p)
        · exact (sx p).up (D.mono (by omega))
        · exact a.stored p
      · intro T g give
        have old : extend R x ⊑ₚ T := by
          rintro u (v|⟨k,rfl⟩)
          · exact g v
          · exact give (.inl k) ((sx k).up (D.mono (by omega)))
        have out := a.emit T old (fun k p => give (.inr k) (p.up (D.mono (Nat.le_succ _))))
        unfold responseData at out
        generalize (ger x hx).val = z at out ⊢
        cases z <;> exact out
      · change Fintype.card (I ⊕ a.key) ≤ _
        rw [Fintype.card_sum]
        exact Nat.add_le_add dim (a.room.trans (Nat.mul_le_mul_left _ a.limit))
    generalize (O.play e valid ger hd hm hη hi box).val = ans at h ⊢
    cases ans with
    | inl z =>
      let a := (saved (.inl z) h).choose
      have one : 1 ≤ N := by unfold N calls cutBudget;omega
      exact ⟨a.key,a.value,a.steps,a.limit.trans (Nat.le_mul_of_pos_left _ one),
        a.room,a.stored,a.emit⟩
    | inr z =>
      change ∀ k, _ ∧ _ at h
      let a := fun k => (saved (.inr (z.ms k)) (h k).2).choose
      refine ⟨(Σ k : Fin N, (a k).key) ⊕ Fin N,Sum.elim (fun p => (a p.1).value p.2) z.μ.w,
        N*(b.H^k+1),le_rfl,?_,?_,?_⟩
      · rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
        have cost (t) : Fintype.card (a t).key ≤ b.H+(b.H+1)*b.H^k :=
          (saved (.inr (z.ms t)) (h t).2).choose_spec
        have v := sum_le_sum (s:=univ) (fun t _ => cost t)
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at v
        exact (Nat.add_le_add_right v N).trans (by unfold N;ring_nf;exact le_rfl)
      · rintro (p|p)
        · exact (a p.1).stored p.2
        · exact (h p).1.up (D.mono peak)
      · intro T g give
        exact ⟨fun i => give (.inr i) (h i).1,fun i =>
          (a i).emit T g (fun k => give (.inl ⟨i,k⟩))⟩

end FixedPoint.Bits
