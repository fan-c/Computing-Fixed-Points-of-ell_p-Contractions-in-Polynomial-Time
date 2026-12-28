import FixedPoint.Forward
import FixedPoint.Headline
import FixedPoint.CoarseTable

/-! Both EAH invocations with their concrete response functions. The
successful payload contains the point just evaluated by the fine oracle. -/
noncomputable section
open Finset
namespace FixedPoint
open EAH Features

variable {J E C A : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C] [Fintype A]
  {P : Problem J} {a : Atoms J A} {w : J → Law A} {g : Grid P a w E}
  (O : EAH.Oracle)

namespace Region

def play (d : Region g) (n : ℕ) (steps : Enough g n)
    (K : Kit (FineKeys J g.S) P.ζ)
    (size : K.N = calls (Fintype.card (FineKeys J g.S)) P.ζ) :
    Paid K.N (1+K.N) K.N 0 (Fintype.card (FineKeys J g.S)) K.N ({x : J → ℝ // (∃ q, x = d.query n q) ∧ InCube x ∧ P.accept x} ⊕
      {t : Trial g (Fin K.N) // t.I = d.I ∧ t.fine = d.fine}) := by
  classical
  rw [size]
  let B : Box (FineKeys J g.S) := ⟨fun _ => -1, fun _ => 1⟩
  let respond : Forward.Answer 1 0 0 0 (Fintype.card (FineKeys J g.S))
      (calls (Fintype.card (FineKeys J g.S)) P.ζ) B (d.saved n steps) P.ζ
      {x : J → ℝ // (∃ q, x = d.query n q) ∧ InCube x ∧ P.accept x} := by
    intro x hx
    let q : FineGuess J := fun j => ⟨decode (S := g.S) (fun i => x (j,i)),
      decode_feasible _ (fun i => abs_le.mpr (hx (j,i)))⟩
    let x' := (Scalar.point d n q).val
    have hx' : x' = d.query n q := Scalar.point_eq d n q
    refine (Paid.query P x').map ?_
    intro y
    let recd := (Scalar.evaluate P.γ P.p x' y.val).val
    have eq : recd = (P.G x',dp P.p (P.F x') x') := by
      unfold recd
      rw [y.property]
      exact Scalar.evaluate_eq P x'
    by_cases hit : recd.2 ≤ P.ε / 2
    · exact .inl ⟨x',⟨q,hx'⟩,hx'.symm ▸ d.cube n steps q,by rw [eq] at hit;exact hit⟩
    have h : ¬P.accept (d.query n q) := by rw [eq,hx'] at hit;exact hit
    have he : flat g q = x := by
      funext i
      exact decode_eq (fun k => x (i.1,k)) i.2
    let gr := (Scalar.fineRow d.I g.v d.fine g.S x' recd.1).val
    let record : d.Sample n := ⟨⟨q,h⟩,x',recd.1,gr,hx',congrArg Prod.fst eq,rfl⟩
    refine .inr ⟨record,?_⟩
    rw [← he,d.saved_eq]
    change d.payoff x' q ≤ P.ζ
    rw [hx']
    exact d.ger n steps q
  let run := Forward.solve .fine (by intro i; norm_num [B]) respond le_rfl le_rfl O P.zeta_pos
    P.zeta_lt_one.le (by intro i; norm_num [B])
  refine (run.resize (Nat.mul_one _) (by rw [Nat.mul_zero,Nat.zero_add])
    (by simp [Level.inner]) (by simp [Level.outer]) le_rfl le_rfl).map ?_
  rintro (h|⟨ms,μ,_,hr⟩)
  · exact .inl h
  let xs := fun i => (ms i).x
  let rs := fun i => (ms i).row
  let cert := (Scalar.certificate d.I g.v μ xs rs).val
  have eq : cert = d.I.cert g.v μ xs (fun i => P.G (xs i)) := by
    unfold cert
    rw [Scalar.certificate_eq,show rs = fun i => P.G (xs i) from funext fun i => (ms i).valid]
  refine .inr ⟨⟨d.I,d.fine,d.lo,d.hi,d.small,xs,
    fun i => by unfold xs;rw [(ms i).point];exact d.inside n steps (ms i).guess.val,
    fun i => by unfold xs;rw [(ms i).point];exact d.cube n steps (ms i).guess.val,
    fun i => by unfold xs;rw [(ms i).point];exact (ms i).guess.property,
    μ,cert,eq,?_⟩,rfl,rfl⟩
  refine hr.map id (fun _ => rfl) (fun q =>
    ⟨⟨flat g q,fun i => abs_le.mp (coeff_box (q i.1).property i.2)⟩,fun i _ => ?_⟩)
  exact d.saved_eq n steps (ms i) q

end Region

namespace Frame
variable (f : Frame g C) (n : ℕ) (K : Kit (FineKeys J g.S) P.ζ)

abbrev Accepted := {x : J → ℝ // (∃ k hk q, x = (f.cell k hk).query n q) ∧ InCube x ∧ P.accept x}

def answer (steps : Region.Enough g n)
    (size : K.N = calls (Fintype.card (FineKeys J g.S)) P.ζ) :
    Forward.Answer K.N (1+K.N) K.N 0
      (max (Fintype.card (FineKeys J g.S)) (Fintype.card (CoarseKeys J C g.S)))
      (max K.N (calls (Fintype.card (CoarseKeys J C g.S)) P.ζ)) f.labels.box (f.measured K) P.ζ (f.Accepted n) := by
  classical
  intro x hx
  let b := fun (l : Hyp J) (j : J) (c : C) => decode (S := g.S) (fun k => x (l,j,c,k))
  let q : ∀ l, g.Guess l := fun l => ⟨fun j e => b l j (f.labels.tag j e),by
    obtain ⟨q,hq⟩ := f.labels.lift x hx
    have e : (fun j e => b l j (f.labels.tag j e)) = (q l).val :=
      funext fun j => funext fun e => (hq l j e).symm
    rw [e];exact (q l).property⟩
  let values := (Scalar.endpoints g q).val
  let choice := crossing g f.ax f.active q values (Scalar.endpoints_eq g q)
  let k := choice.val
  have hk : ∀ j, k j < f.ax.n j := choice.property.1
  refine ((Region.play O (f.cell k hk) n steps K size).resize rfl rfl rfl rfl
    (le_max_left _ _) (le_max_left _ _)).map ?_
  rintro (⟨x,hu,hc,hx⟩|⟨t,hI,hf⟩)
  · exact .inl ⟨x,⟨k,hk,hu⟩,hc,hx⟩
  let ok := fun l => pairing t.c (g.read (q l).val) + g.margin * D t.c g.α ≤ 0
  have existsLabel : ∃ l, ok l := by
    have h := choice.property.2.2
    change t.I = (f.cell choice.val hk).I at hI
    rw [← f.box choice.val hk,← hI] at h
    exact h t.c (by rw [t.c_eq];exact t.I.cert_sign g.v t.μ t.x _ t.proper)
      (by rw [t.c_eq];exact t.I.cert_cube g.v t.μ t.x (fun i => P.F (t.x i)) (fun i => P.maps (t.cube i)) g.ends t.proper)
  let table := (Scalar.payoffs g t.c values).val
  let l := Scan.minimum table
  have best : ok l.val := by
    obtain ⟨i,hi⟩ := existsLabel
    have u : table l.val ≤ table i := (Scan.minimum_spec table).1 i
    unfold table values at u
    rw [Scalar.payoffs_eq,Scalar.endpoints_eq] at u
    exact u.trans hi
  have ht : ∀ j, (w j).avg (fun u => flag (t.win j u)) ≤ f.cap := by
    intro j
    unfold Trial.win
    rw [hf]
    exact f.light k hk j
  let m : f.Move K := (l.val,⟨t,ht,k,hk,hI,hf⟩)
  have he := f.rows_blocks K m q b (fun _ _ _ => rfl)
  simp only [b,decode_eq] at he
  refine .inr ⟨m,?_⟩
  rw [measured_eq]
  exact he.le.trans (best.trans P.zeta_pos.le)

structure Posted where
  B : Type
  [finite : Fintype B]
  R : Round g (Fin K.N) B
  sparse : Fintype.card B ≤ Fintype.card (CoarseKeys J C g.S) + 1
  retained : ∀ l i, ∃ k hk, (R.boxes l i).I = (f.cell k hk).I ∧
    (R.boxes l i).fine = (f.cell k hk).fine

attribute [instance] Posted.finite

def play [Nonempty C] (steps : Region.Enough g n)
    (size : K.N = calls (Fintype.card (FineKeys J g.S)) P.ζ) :
    Paid (calls (Fintype.card (CoarseKeys J C g.S)) P.ζ * K.N)
      (calls (Fintype.card (CoarseKeys J C g.S)) P.ζ * (1+K.N) +
        (1+calls (Fintype.card (CoarseKeys J C g.S)) P.ζ))
      (calls (Fintype.card (CoarseKeys J C g.S)) P.ζ * K.N)
      (calls (Fintype.card (CoarseKeys J C g.S)) P.ζ)
      (max (Fintype.card (FineKeys J g.S)) (Fintype.card (CoarseKeys J C g.S)))
      (max K.N (calls (Fintype.card (CoarseKeys J C g.S)) P.ζ)) (f.Accepted n ⊕ Posted f K) := by
  let run := Forward.solve .coarse f.labels.valid (answer O f n K steps size)
    (le_max_right _ _) (le_max_right _ _) O P.zeta_pos P.zeta_lt_one.le f.labels.bounded
  refine (run.resize rfl rfl rfl (by simp [Level.outer]) le_rfl le_rfl).map ?_
  rintro (h|⟨ms,μ,sparse,hr⟩)
  · exact .inl h
  let l := fun i : μ.Support => (ms i.val).1
  let T := fun (_ : Hyp J) (i : μ.Support) => (ms i.val).2.val
  have hc : (Fintype.card μ.Support:ℝ) ≤ Fintype.card (CoarseKeys J C g.S) + (1:ℝ) := by
    exact_mod_cast sparse
  refine .inr ⟨μ.Support,⟨T,μ.onSupport.marginal l,μ.onSupport.given l,f.cap,
    fun _ i => (ms i.val).2.property.1,?_,f.coarseBudget,?_⟩,sparse,
      fun _ i => (ms i.val).2.property.2⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc f.pos)
      (Nat.cast_nonneg _)).trans f.fineBudget
  · rw [measured_eq] at hr
    refine (μ.restrict hr).map (fun i => (l i,i)) (μ.onSupport.factor l) ?_
    intro q
    exact ⟨⟨f.labels.flat q,f.labels.encode q⟩,fun i _ => f.rows_flat K (ms i.val) q⟩

end Frame

namespace Driver

/-- A pass with the actual game receipt, charged preparation and
partition work, and either the score table on failure or a final hit.
The indices tie the counters to the same branch as the returned point. -/
inductive Passes (P : Problem J) : ℕ → ℕ → ℕ → ℕ → Type where
  | hit (z : Ledger) (prep split : ℕ)
      (f : z.fine ≤ P.Nc*P.Nf) (c : z.coarse ≤ P.Nc)
      (shape : z.fits (max P.nf P.outerDim) (max P.Nf P.Nc)) :
      Passes P 1 z.queries z.programs (prep+split)
  | update {n q l r : ℕ} (z : Ledger) (prep split scores : ℕ)
      (f : z.fine ≤ P.Nc*P.Nf) (c : z.coarse ≤ P.Nc)
      (shape : z.fits (max P.nf P.outerDim) (max P.Nf P.Nc))
      (tail : Passes P n q l r) :
      Passes P (n+1) (q+z.queries) (l+z.programs) (prep+split+scores+r)

structure Output (P : Problem J) (b : State J) where
  rounds : ℕ
  x : J → ℝ
  trace : Schedule P b rounds x
  queries : ℕ
  programs : ℕ
  profileCharge : ℕ
  visits : Passes P rounds queries programs profileCharge
  q_ok : queries ≤ rounds * (P.Nc*P.Nf)
  l_ok : programs ≤ rounds * (P.Nc*(1+P.Nf)+(1+P.Nc))

end Driver
end FixedPoint
