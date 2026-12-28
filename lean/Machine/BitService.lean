import Machine.BitPlan

noncomputable section
open Finset
namespace FixedPoint.Bits

open RatGame Tariff Tariff.Finite EAH
variable {b : Size} {D : Band b} {O : Engine} {A : API} {e : Level}
  {I M H : Type} [Fintype I] {J : Type} [Fintype J] {P : Data J}
  {B : Box I} {U : Rows I M} {η : ℝ} {q l f c d m : ℕ}

theorem dyadic {x : ℝ} {n : ℕ} (h : x ∈ Set.Icc (0:ℝ) 1)
    (v : ∃ k : ℕ, x = k/(2:ℝ)^n) : Short n x := by
  obtain ⟨k,y⟩ := v
  refine On.short ?_ (int2.pow n) (by positivity) le_rfl h
  unfold On;rw [y,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
  exact intN k

abbrev Queries (P : Data J) (grid : Bool) : API := fun _ _ => Query P grid

theorem queries_ok {grid : Bool} (h : ∀ x, InCube x → ∀ j, Short b.H (P.O x j)) :
    Meets D (Queries P grid) := by
  intro i j R p n q l a _ T y
  cases a with
  | point x hx _ _ => exact ⟨fun k => y ⟨(h x hx k).up (D.base _)⟩⟩

/-- The center width depends on the box, dimension and tolerance,
independently of the bits returned in previous responses. -/
def Origin (v : ℕ) (g : Forward.Answer q l f c d m B U 0 H)
    (a : H ⊕ M) :=
  ∃ x hx, (∀ i, Short v (x i)) ∧ Sum.map id Subtype.val (g x hx).val = a

def Delivered (v w : ℕ) (g : Forward.Answer q l f c d m B U 0 H) {N : ℕ} :
    H ⊕ Certificate B U η N → Prop
  | .inl h => Origin v g (.inl h)
  | .inr z => ∀ i, Short w (z.μ.w i) ∧ Origin v g (.inr (z.ms i))

/-- Standard bounded rational distribution service. Short row data are
required only for legal calls in the specified center budget. -/
structure Distribution (D : Band b) (O : Engine) : Prop where
  deliver : ∀ {I M H : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {B : Box I} {U : Rows I M} {η : ℝ} {q l f c d m : ℕ}
    (e : Level) (valid : ∀ i, B.lo i ≤ B.hi i) (ger : Forward.Answer q l f c d m B U 0 H)
    (hd : Fintype.card I ≤ d) (hm : calls (Fintype.card I) η ≤ m)
    (hη : 0 < η) (hi : η ≤ 1) (box : ∀ i, -2 ≤ B.lo i ∧ B.hi i ≤ 2)
    (i j : ℕ), i+1 ≤ j → Fintype.card I ≤ b.H → calls (Fintype.card I) η ≤ b.H →
    Short (D.W i) η → (∀ k, Short (D.W i) (B.lo k) ∧ Short (D.W i) (B.hi k)) →
    (∀ x hx, (∀ k, Short (D.W (i+1)) (x k)) → ∀ z,
      (ger x hx).val = Sum.inr z → Short (D.W j) (U.c z.val) ∧ ∀ k, Short (D.W j) (U.g z.val k)) →
    Delivered (D.W (i+1)) (D.W (j+1)) ger (O.play e valid ger hd hm hη hi box).val

inductive Request {b : Size} (D : Band b) (A : API) (O : Engine) (e : Level) : API
  | invoke {I M H : Type} [Fintype I] [Nonempty I] [DecidableEq I]
      {R : Ports} {B : Box I} {U : Rows I M} {η : ℝ} {q l f c d m k i j : ℕ}
      (levels : i+1 ≤ j) (dim : Fintype.card I ≤ b.H) (budget : calls (Fintype.card I) η ≤ b.H)
      (valid : ∀ i, B.lo i ≤ B.hi i) (ger : Forward.Answer q l f c d m B U 0 H)
      (hd : Fintype.card I ≤ d) (hm : calls (Fintype.card I) η ≤ m)
      (hη : 0 < η) (hi : η ≤ 1) (box : ∀ i, -2 ≤ B.lo i ∧ B.hi i ≤ 2)
      (finish : H → Ports → Type) (keep : M → Ports → Type)
      (move : ∀ a S T, S ⊑ₚ T → keep a S → keep a T)
      (tol : η ∈ₚ R) (corners : ∀ i, B.lo i ∈ₚ R × B.hi i ∈ₚ R)
      (body : ∀ S, R ⊑ₚ S → ∀ x hx, (∀ i, x i ∈ₚ S) →
        Code b D A S (b.H^k) q l (responseData U finish keep x (ger x hx).val) (i+1) j) :
      Request D A O e i (j+1) R (Sum.elim finish (result keep) (O.play e valid ger hd hm hη hi box).val)
        (calls (Fintype.card I) η*(b.H^k+1)) (calls (Fintype.card I) η*q)
        (calls (Fintype.card I) η*l+(1+calls (Fintype.card I) η))

theorem request_ok (backend : Distribution D O) (base : Meets D A) :
    Meets D (Request D A O e) := by
  intro i j R p n q l a r T y
  cases a with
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
    have saved (t) (origin : Origin (D.W (i+1)) ger t) :
        Nonempty (Sum.elim finish (record U keep) t T) := by
      obtain ⟨x,hx,sx,rfl⟩ := origin
      have w := rows x hx sx T (fun v => y ⟨v.down.up (D.mono (Nat.le_succ _))⟩)
      unfold responseData at w
      generalize (ger x hx).val = z at w ⊢
      cases z <;> exact w
    generalize (O.play e valid ger hd hm hη hi box).val = ans at h ⊢
    cases ans with
    | inl z => exact saved (.inl z) h
    | inr z =>
      change ∀ k, _ ∧ _ at h
      exact ⟨(fun k => y ⟨(h k).1⟩),fun k => (saved (.inr (z.ms k)) (h k).2).some⟩

end FixedPoint.Bits
