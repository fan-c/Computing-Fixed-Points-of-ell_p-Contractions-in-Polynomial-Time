import FixedPoint.OpOracle

/-! The EAH service can return the data attached to the responses it used.
It may repeat a saved response to pad the list. Internal search is opaque.
There is no hypothesis about a fixed point in this interface. -/
noncomputable section
namespace FixedPoint.Tariff.Finite
open One.Paper RatGame EAH

variable {I M H : Type} [Fintype I] {B : Box I} {U : Rows I M} {η : ℝ}
  {N : ℕ} {O : Engine} {R : Ports}

def Answered (F : H → Type 1) (W : M → Type 1) (U : Rows I M) (x : I → ℝ) :
    H ⊕ {a // U.u a x ≤ 0} → Type 1 :=
  Sum.elim F (fun a => W a.val × PLift (RationalRow U a.val))

def Supplied (F : H → Type 1) (W : M → Type 1) :
    H ⊕ Certificate B U η N → Type 1 :=
  Sum.elim F (fun z => PLift (∀ i, z.μ.w i ∈ Q) × ∀ i, W (z.ms i))

/-- The numeric game input is taken from stored coordinates. -/
structure Submitted (B : Box I) (η : ℝ) where
  box : Box I
  fee : ℝ
  exact_box : box = B
  exact_fee : fee = η

/-- This is the Type-valued version of the distribution oracle. The
arbitrary types F and W denote records saved by the response routines. -/
structure Relay (O : Engine) where
  play : ∀ {I M H : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {B : Box I} {U : Rows I M} {η : ℝ} {q l f c d m : ℕ}
    (e : Level) (valid : ∀ i, B.lo i ≤ B.hi i) (ger : Forward.Answer q l f c d m B U 0 H)
    (hd : Fintype.card I ≤ d) (hm : calls (Fintype.card I) η ≤ m)
    (hη : 0 < η) (hi : η ≤ 1) (box : ∀ i, -2 ≤ B.lo i ∧ B.hi i ≤ 2)
    (F : H → Type 1) (W : M → Type 1),
    Submitted B η → η ∈ Q → (∀ i, B.lo i ∈ Q ∧ B.hi i ∈ Q) →
    (∀ x hx, (∀ i, x i ∈ Q) → Answered F W U x (ger x hx).val) →
    Supplied F W (O.play e valid ger hd hm hη hi box).val

abbrev Center (B : Box I) := {x : I → ℝ // B.inside x ∧ ∀ i, x i ∈ Q}

variable {q₀ l₀ f₀ c₀ d₀ m₀ : ℕ}

def HitAt (ger : Forward.Answer q₀ l₀ f₀ c₀ d₀ m₀ B U 0 H) (h : H) : Prop :=
  ∃ x : Center B, (ger x.val x.property.1).val = Sum.inl h

def RowAt (ger : Forward.Answer q₀ l₀ f₀ c₀ d₀ m₀ B U 0 H) (t : M) : Prop :=
  ∃ x : Center B, ∃ ht, (ger x.val x.property.1).val = Sum.inr ⟨t,ht⟩

/-- Every output index, including a zero of the law, has a legal center.
This uses only rationality of the answered rows. No payload is chosen. -/
theorem origins [Nonempty I] [DecidableEq I] (o : O.rational)
    (e : Level) (valid : ∀ i, B.lo i ≤ B.hi i)
    (ger : Forward.Answer q₀ l₀ f₀ c₀ d₀ m₀ B U 0 H)
    (hd : Fintype.card I ≤ d₀) (hm : calls (Fintype.card I) η ≤ m₀)
    (hη : 0 < η) (hi : η ≤ 1) (box : ∀ i, -2 ≤ B.lo i ∧ B.hi i ≤ 2)
    (tol : η ∈ Q) (corners : ∀ i, B.lo i ∈ Q ∧ B.hi i ∈ Q)
    (rows : ∀ x hx, (∀ i, x i ∈ Q) →
      Sum.elim (fun _ => True) (fun a => RationalRow U a.val) (ger x hx).val) :
    Pass (HitAt ger) (RowAt ger) (O.play e valid ger hd hm hη hi box).val := by
  apply o e valid ger hd hm hη hi box _ _ tol corners
  intro x hx rx
  have t := rows x hx rx
  generalize g : (ger x hx).val = y at t ⊢
  cases y with
  | inl _ => exact ⟨⟨x,hx,rx⟩,g⟩
  | inr a => exact ⟨⟨⟨x,hx,rx⟩,a.property,g⟩,t⟩

/-- Select only rational centers inside the distribution service. At a
hit take the response from that center. Otherwise associate one response
to each output slot. These describe the saved callbacks of the service. -/
def relay (o : O.rational) : Relay O where
  play := by
    intro I M H _ _ _ B U η q l f c d m e valid ger hd hm hη hi box F W _ tol corners answer
    have sent := origins o e valid ger hd hm hη hi box tol corners (by
      intro x hx rx
      have t := answer x hx rx
      generalize (ger x hx).val = y at t ⊢
      cases y with
      | inl _ => exact trivial
      | inr _ => exact t.2.down)
    generalize (O.play e valid ger hd hm hη hi box).val = y at sent ⊢
    cases y with
    | inl h =>
      change HitAt ger h at sent
      let x := sent.choose
      have t := answer x.val x.property.1 x.property.2
      rw [show (ger x.val x.property.1).val = Sum.inl h from sent.choose_spec] at t
      exact t
    | inr z =>
      refine ⟨⟨sent.1⟩,fun i => ?_⟩
      have atRow : RowAt ger (z.ms i) := sent.2 i
      let x := atRow.choose
      have t := answer x.val x.property.1 x.property.2
      rw [show (ger x.val x.property.1).val = Sum.inr
        ⟨z.ms i,atRow.choose_spec.choose⟩ from atRow.choose_spec.choose_spec] at t
      exact t.1

variable {keep : M → Ports → Type} {n q l : ℕ}

def combined (z : Certificate B U η N)
    (a : ∀ i, Delivery R (record U keep (z.ms i)) n q l) : Ports :=
  fun x => R x ⊕ {i // z.μ.w i = x} ⊕ Σ i, (a i).frame x

def assemble (ram : Store R) (z : Certificate B U η N) (r : ∀ i, z.μ.w i ∈ Q)
    (a : ∀ i, Delivery R (record U keep (z.ms i)) n q l) : Store (combined z a) where
  get t := Sum.elim (fun i => ram.get i)
    (Sum.elim (fun i => z.μ.w i.val) (fun i => (a i.1).memory.get i.2)) t
  valid t := by
    rcases t with i|i|i
    · exact ram.valid i
    · exact i.property
    · exact (a i.1).memory.valid i.2
  rational t := by
    rcases t with i|i|i
    · exact ram.rational i
    · exact i.property ▸ r i.val
    · exact (a i.1).memory.rational i.2

def delivered (z : Certificate B U η N)
    (a : ∀ i, Delivery R (record U keep (z.ms i)) n q l)
    (move : ∀ a S T, S ⊑ₚ T → keep a S → keep a T) :
    result keep z (combined z a) := by
  refine ⟨fun i => .inr (.inl ⟨i,rfl⟩),?_⟩
  intro i
  have g : (a i).frame ⊑ₚ combined z a := fun j => .inr (.inr ⟨i,j⟩)
  let p := (a i).out
  exact ⟨move _ _ _ g p.1,g p.2.1,fun j => g (p.2.2 j)⟩

theorem Relay.rational (r : Relay O) : O.rational := by
  intro I M H _ _ _ B U η q l f c d m e valid ger hd hm hη hi box hit good tol corners answer
  let F := fun a => ULift.{1} (PLift (hit a))
  let W := fun t => ULift.{1} (PLift (good t))
  have sent := r.play e valid ger hd hm hη hi box F W ⟨B,η,rfl,rfl⟩ tol corners (by
    intro x hx rx
    have g := answer x hx rx
    generalize (ger x hx).val = y at g ⊢
    cases y with
    | inl _ => exact ⟨⟨g⟩⟩
    | inr _ => exact ⟨⟨⟨g.1⟩⟩,⟨g.2⟩⟩)
  generalize (O.play e valid ger hd hm hη hi box).val = y at sent ⊢
  cases y with
  | inl _ => exact sent.down.down
  | inr _ => exact ⟨sent.1.down,fun i => (sent.2 i).down.down⟩

theorem relay_iff : Nonempty (Relay O) ↔ O.rational :=
  ⟨fun ⟨r⟩ => r.rational,fun g => ⟨relay g⟩⟩

/-- Keep the full visit allowance, covering the actual saved responses
and any internal calls whose results the oracle does not return. -/
structure Allowance (cap : ℕ) where
  saved : ℕ
  le : saved ≤ cap

def Allowance.bill {cap : ℕ} (a : Allowance cap) := a.saved + (cap - a.saved)

theorem Allowance.full {cap : ℕ} (a : Allowance cap) : a.bill = cap :=
  Nat.add_sub_of_le a.le

def savedRows {n : ℕ} (cost : Fin N → ℕ) (h : ∀ i, cost i ≤ n) : Allowance (N*n) :=
  ⟨∑ i, cost i,(Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans (by simp)⟩

def savedHit {n : ℕ} (pos : 1 ≤ N) (cost : ℕ) (h : cost ≤ n) : Allowance (N*n) :=
  ⟨cost,h.trans (by simpa using Nat.mul_le_mul_right n pos)⟩

variable {A : Service} {b : Size}

def wrap (r : Relay O) (e : Level) (svc : Handler A) :
    Handler (Games b A O e) := by
  intro R W n u v cmd ram
  cases cmd with
  | @invoke I M H _ _ _ _ B U η q l f c d m k valid ger hd hm hη hi box finish keep move tol corners body =>
    let data : Submitted B η :=
      ⟨⟨fun i => ram.get (corners i).1,fun i => ram.get (corners i).2⟩,ram.get tol,
        by simp only [Store.valid],ram.valid tol⟩
    let ok := fun z => Delivery R (finish z) (b.H^k) q l
    let payload := fun z => Delivery R (record U keep z) (b.H^k) q l
    have respond (x : I → ℝ) (hx : B.inside x) (rx : ∀ i, x i ∈ Q) :
        Answered ok payload U x (ger x hx).val := by
      let cmd := body (extend R x) (fun a => .inl a) x hx (fun i => .inr ⟨i,rfl⟩)
      let a := cmd.execute svc (ram.grow x rx)
      have z : Delivery R (responseData U finish keep x (ger x hx).val) (b.H^k) q l :=
        ⟨a.frame,fun i => a.old (.inl i),a.memory,a.out,a.work,a.evals,a.lps,
          a.work_le,a.evals_le,a.lps_le⟩
      generalize (ger x hx).val = y at z ⊢
      cases y with
      | inl _ => exact z
      | inr _ => exact ⟨z,⟨z.memory.rational z.out.2.1,fun i => z.memory.rational (z.out.2.2 i)⟩⟩
    have ans := r.play e valid ger hd hm hη hi box ok payload data
      (ram.rational tol) (fun j => ⟨ram.rational (corners j).1,ram.rational (corners j).2⟩) respond
    generalize (O.play e valid ger hd hm hη hi box).val = y at ans ⊢
    cases y with
    | inl _ =>
      have pos : 1 ≤ calls (Fintype.card I) η := Nat.succ_pos _
      let w := savedHit pos (ans.work+1) (Nat.succ_le_succ ans.work_le)
      let v := savedHit pos ans.evals ans.evals_le
      let l := savedHit pos ans.lps ans.lps_le
      exact ⟨ans.frame,ans.old,ans.memory,ans.out,w.bill,v.bill,l.bill+(1+calls (Fintype.card I) η),
        w.full.le,v.full.le,Nat.add_le_add_right l.full.le _⟩
    | inr z =>
      let w := savedRows (fun i => (ans.2 i).work+1) (fun i => Nat.succ_le_succ (ans.2 i).work_le)
      let v := savedRows (fun i => (ans.2 i).evals) (fun i => (ans.2 i).evals_le)
      let l := savedRows (fun i => (ans.2 i).lps) (fun i => (ans.2 i).lps_le)
      exact ⟨_,fun i => .inl i,assemble ram z ans.1.down ans.2,delivered z ans.2 move,
        w.bill,v.bill,l.bill+(1+calls (Fintype.card I) η),w.full.le,v.full.le,
        Nat.add_le_add_right l.full.le _⟩

def handler {J : Type} [Fintype J] [Nonempty J] (P : Problem J) (u : Review.Mode)
    (d : RationalData (Review.gameData P u)) (r : Relay O) :
    Handler (Coarse b (Review.gameData P u) u.transmit O) :=
  wrap r .coarse (wrap r .fine (device P u d))

end FixedPoint.Tariff.Finite
