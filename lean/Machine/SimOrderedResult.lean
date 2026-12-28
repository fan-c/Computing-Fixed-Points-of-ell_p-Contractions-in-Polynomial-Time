import Machine.SimOrders

/-! Fixed-order specialization of the actual completion theorem.
Numerical obligations can use both checked scans at the controller's
word cutoff and fuel. The external service is quantified afterwards. -/
noncomputable section
namespace FixedPoint.Online.Proof.Selection
open RatGame Cells
variable {S : Type} {p : Env S} {r₀ ζ : ℝ} {s : Scale r₀ ζ} {w : ℕ}

structure Available (p : Env S) (s : Scale r₀ ζ) (w : ℕ) : Prop where
  labels : ∀ {J : Type} {state : FixedPoint.State J} {d : J} {prof : Profile}
    (z : prof.Models state d) (j : ℕ) (a : Point S), LabelsReady s z j a →
    ∃ b, Runs p Finite.labels a b ∧ Same a b markScratch ∧
      (∀ i k, i ≠ j → cell b "2/tag" i k = cell a "2/tag" i k) ∧
      ∀ i : s.Edge, cell b "2/tag" j i.val = tagAt s z i
  vertex : ∀ (D : Draft.Span) (a : Point S) (idx : E) (i : ℕ), Pieces s.shape D w a →
    val a.mem idx = i → num a "degree" = s.shape.n → num a "S" = dim s.shape →
    ∃ b, Runs p (Finite.vertex idx) a b ∧ Same a b allVertex ∧
      ∀ key : s.shape.Key, (values b (keyPos s.shape key):ℝ) = s.shape.φ₀I D i key

theorem reserve {b : Tariff.Size} (D : Bits.Band b) (i n : ℕ) (len : n+1 ≤ b.H) :
    termWidth (thetaBits (D.W i)) n ≤ D.W (i+1) := by
  have high := D.base i
  have low := b.ample
  have h : b.H ≤ b.H^104+1 := (Nat.le_self_pow (by decide : 104 ≠ 0) _).trans (Nat.le_succ _)
  have t : 8*b.H ≤ (b.H^104+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) h
  refine le_trans ?_ (D.table i)
  calc
    _ ≤ 8*D.W i * (n+1) := by
      unfold termWidth thetaBits
      nlinarith [Nat.mul_le_mul_right n (show 3 ≤ D.W i by omega)]
    _ ≤ 8*D.W i * b.H := Nat.mul_le_mul_left _ len
    _ = D.W i*(8*b.H) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ t

variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}

theorem available (size : Games.Fits p P level) :
    Available p (Design.scale (rounded P p.x.snap))
      ((Bits.EndFinite.band P (digits p.x) level p.x.snap).W 1) := by
  let X := rounded P p.x.snap
  let b := Tariff.Finite.capacity X
  let D := Bits.EndFinite.band P (digits p.x) level p.x.snap
  have f := Tariff.Finite.fits X
  have u : b.H ≤ p.K := (messages b).1.trans ((le_max_left _ _).trans size.1)
  have v : D.W 32 ≤ p.W := (le_max_right _ _).trans size.2
  have h := (D.base 32).trans v
  have dim_eq : dim (Design.scale X).shape = Fintype.card (Design.scale X).shape.Key := by
    simp only [dim,Draft.Shape.Key,Draft.Shape.Tag,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Fintype.card_option]
  have db := dim_eq.le.trans f.basis
  constructor
  · intro J state d prof z j a ready
    exact labels ready (f.edges.trans u) (f.marks.trans u) (f.marks.trans h)
  intro C a idx i table value degree count
  exact vertex table value degree count (db.trans u) (db.trans h)
    ((reserve D 1 _ f.degree).trans ((D.mono (by decide : 1+1 ≤ 32)).trans v))

/-- There is no order parameter, selector correctness assumption,
interpretation of the terminal test, or successful-run premise. The
remaining table implementation must still be proved. -/
theorem finiteOrdered (v : ℝ) (level : ℕ) :
    ∃ k₀, ∀ k, k₀ ≤ k → ∀ (x : Input) [NeZero x.d] (P : Problem (Fin x.d)),
      P.p = v → (x.p:ℝ) = P.p → (x.eps:ℝ) = P.ε →
      let X := rounded P x.snap
      let ord := orders X
      let lab := Isolate.lab k x
      let width := (Bits.EndFinite.band P (digits x) level x.snap).W 1
      (Available lab (Design.scale X) width → Games.LocalGame lab P level ord) →
      ∀ (S : Type) (o : Service S), MapLaw P.F₀ o →
      Games.Backend (configured k x o) P level ord → ∀ b,
      let N := ceiling x k
      let z := run x k o b
      Nonempty (Simulation N N x o b) ∧ z.1.past.length ≤ (totalCost k).eval (inputSize x) ∧
      ∃ y, z.2 = .answer y ∧ Charge.Measured x k z.1 y ∧
        y.length = x.d ∧ InCube (Check.vector x.d y) ∧
        dp P.p (P.F₀ (Check.vector x.d y)) (Check.vector x.d y) ≤ P.ε := by
  obtain ⟨i,base⟩ := finiteMeasured v level
  obtain ⟨j,cap⟩ := ScaleUp.finite v level
  refine ⟨max i j,?_⟩
  intro k hk x _ P hv hp he X ord lab width localWork S o maps backend b
  have u := (cap x P hv he).trans (larger ((le_max_right i j).trans hk))
  have size : Games.Fits lab P level := ⟨u,u⟩
  exact base k ((le_max_left _ _).trans hk) x P hv hp he ord
    (localWork (available size)) S o maps backend b

end FixedPoint.Online.Proof.Selection
