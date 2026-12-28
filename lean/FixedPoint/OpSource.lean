import FixedPoint.OpHeadline

/-! Dispatch the evaluated source formulas, returning the stored output
and a meter. No successful run, trace or complexity certificate is input. -/
noncomputable section
namespace FixedPoint.Review
open Tariff One.Paper RatGame
variable {J : Type} [Fintype J] [Nonempty J] [DecidableEq J]

structure Observation (J : Type) where
  point : J → ℝ
  work : ℕ
  evals : ℕ
  lps : ℕ

/-- At p = 1 we count basic LPs here. Their ordinary LP expansion is
in ordinary. EAH charges include the full response allowances. -/
def metered (I : Instance J) (z : Observation J) : Prop :=
  if h : I.p = 1 then
    let P := I.signed h
    let d := Fintype.card J
    let m := (plan P).Λ
    let k := 32768*d^3*m^3
    let H := 1024 + 8*(d+m+k+(3*d*m+1)+(4+k+k+m)+One.poolLimit d+1)
    z.work ≤ 5+H^46 ∧ z.evals ≤ rounds P*perRound P ∧ z.lps ≤ rounds P*(plan P).K
  else
    let P := I.finite h
    (z.work:ℝ) ≤ 5+P.bound (401*97) ∧ (z.evals:ℝ) ≤ P.bound 742 ∧
      (z.lps:ℝ) ≤ P.bound 744

structure Built (I : Instance J) (a : Answer J) where
  result : Observation J
  same : result.point = a.x
  fits : metered I result

theorem meter_signed (I : Instance J) (h : I.p = 1) (L : BasicLP) (u : Mode)
    (z : Observation J)
    (w : z.work ≤ 5+(Signed.capacity (I.signed h)).H^46)
    (q : z.evals ≤ (One.Paper.solve L (Signed.feedback (I.signed h) u)).q)
    (c : z.lps ≤ (One.Paper.solve L (Signed.feedback (I.signed h) u)).n*(plan (I.signed h)).K) :
    metered I z := by
  obtain ⟨_,_,_,_,n,t,_⟩ := One.Paper.headline L (Signed.feedback (I.signed h) u)
  unfold metered
  rw [dif_pos h]
  exact ⟨w.trans (Nat.add_le_add_left (Nat.pow_le_pow_left
    (Signed.size_bound (I.signed h)) 46) _),q.trans t,c.trans n⟩

omit [DecidableEq J] in
theorem meter_finite (I : Instance J) (h : I.p ≠ 1) (u : Mode) (z : Observation J) :
    let D := gameData (I.finite h) u
    z.work ≤ 5+(Tariff.Finite.capacity D).H^97 →
    z.evals ≤ D.rounds*Drive.queries (Design.scale D) →
    z.lps ≤ D.rounds*Drive.programs (Design.scale D) → metered I z := by
  intro D w q c
  unfold metered
  rw [dif_neg h]
  change (z.work:ℝ) ≤ 5+(I.finite h).bound (401*97) ∧
    (z.evals:ℝ) ≤ (I.finite h).bound 742 ∧ (z.lps:ℝ) ≤ (I.finite h).bound 744
  obtain ⟨x,y,_,_⟩ := Design.resources D
  have same (k : ℕ) : D.bound k = (I.finite h).bound k := by cases u <;> rfl
  rw [← same,← same 742,← same 744]
  refine ⟨le_trans ?_ (add_le_add_left (Tariff.Finite.limit D 97) 5),
    le_trans ?_ (D.to_paper x),le_trans ?_ (D.to_paper y)⟩
  · exact_mod_cast w
  · exact_mod_cast q
  · exact_mod_cast c

def readOutput {R : Ports} {x : J → ℝ} {n q l : ℕ} {v : ℝ} (test : Meter v 5)
    (z : Delivery R (fun S => ∀ j, x j ∈ₚ S) n q l) :
    {a : Observation J // a.point = x ∧ a.work ≤ 5+n ∧ a.evals ≤ q ∧ a.lps ≤ l} :=
  ⟨⟨fun j => z.memory.get (z.out j),test.ops+z.work,z.evals,z.lps⟩,
    funext fun j => z.memory.valid (z.out j),Nat.add_le_add test.fits z.work_le,
    z.evals_le,z.lps_le⟩

def assemble_signed (L : BasicLP) (u : Mode) (I : Instance J) (h : I.p = 1)
    (test : Meter (flag (I.p = 1)) 5) :
    let P := I.signed h
    let y := One.Paper.solve L (Signed.feedback P u)
    Delivery (Ports.one P.ε) (fun S => ∀ j, y.x j ∈ₚ S)
      ((Signed.capacity P).H^46) y.q (y.n*(plan P).K) →
    {a : Observation J // a.point = y.x ∧ metered I a} := by
  intro P y z
  let a := readOutput (x:=y.x) test z
  exact ⟨a.val,a.property.1,meter_signed I h L u a.val a.property.2.1
    a.property.2.2.1 a.property.2.2.2⟩

def signed_read (L : BasicLP) (u : Mode) (I : Instance J) (h : I.p = 1)
    (test : Meter (flag (I.p = 1)) 5) (e : I.ε ∈ Q) (m : RationalMap u I) :
    {a : Observation J // a.point = (One.Paper.solve L (Signed.feedback (I.signed h) u)).x ∧
      metered I a} := by
  exact assemble_signed L u I h test ((Signed.compute u L (I.signed h)).execute
    (Signed.handler (I.signed h) u L m) (Store.one (a:=(I.signed h).ε) e))

def finite_read (O : Engine) (r : Tariff.Finite.Relay O) (u : Mode)
    (I : Instance J) (h : I.p ≠ 1) (test : Meter (flag (I.p = 1)) 5)
    (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    {a : Observation J // a.point = (Design.run (gameData (I.finite h) u) O).val.val ∧
      metered I a} := by
  let D := gameData (I.finite h) u
  have d : RationalData D := by
    cases u with
    | exact => exact ⟨p,e,m rfl⟩
    | grid t => exact rounded_data _ p e t
  let z := (Tariff.Finite.compute (grid:=u.transmit) O D).execute
    (Tariff.Finite.handler (I.finite h) u d r) (Store.pair d.p d.ε)
  let a := readOutput (x:=(Design.run D O).val.val) test z
  exact ⟨a.val,a.property.1,meter_finite I h u a.val a.property.2.1
    a.property.2.2.1 a.property.2.2.2⟩

def source (L : BasicLP) (O : Engine) (r : Tariff.Finite.Relay O)
    (u : Mode) (I : Instance J) (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    Built I (run L O u I) := by
  let test := (route ⟨1024,le_rfl⟩ I.p).execute (Store.one p)
  if accept : test.val = 1 then
    have h : I.p = 1 := by simpa [test.same,flag] using accept
    let a := signed_read L u I h test e m
    exact ⟨a.val,by unfold run;rw [dif_pos h];exact a.property.1,a.property.2⟩
  else
    have h : I.p ≠ 1 := fun g => accept (by simp [test.same,flag,g])
    let a := finite_read O r u I h test p e m
    exact ⟨a.val,by unfold run;rw [dif_neg h];exact a.property.1,a.property.2⟩

theorem source_spec (L : BasicLP) (O : Engine) (r : Tariff.Finite.Relay O)
    (u : Mode) (I : Instance J) (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    let a := run L O u I
    let z := (source L O r u I p e m).result
    z.point = a.x ∧ InCube z.point ∧ (∀ j, z.point j ∈ Q) ∧
      dp I.p (I.F z.point) z.point ≤ I.ε ∧ metered I z ∧ limits I a := by
  let b := source L O r u I p e m
  obtain ⟨x,q,y,l⟩ := rational L O u I r.rational p e m
  exact ⟨b.same,b.same.symm ▸ x,b.same.symm ▸ q,b.same.symm ▸ y,b.fits,l⟩

def evaluated (u : Mode) (I : Instance J)
    (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) : Observation J :=
  let B := rational_solver.choose
  (source (fromSolver B.oracle.simplex) (bridge B.oracle)
    (Tariff.Finite.relay (bridge_rational (pair_law rational_solver.choose_spec))) u I p e m).result

theorem solution_source (u : Mode) (I : Instance J)
    (p : I.p ∈ Q) (e : I.ε ∈ Q) (m : RationalMap u I) :
    let B := rational_solver.choose
    let a := solution u I
    let z := evaluated u I p e m
    z.point = a.x ∧ InCube z.point ∧ (∀ j, z.point j ∈ Q) ∧
      dp I.p (I.F z.point) z.point ≤ I.ε ∧ metered I z ∧
      limits I a ∧ ordinary B u I a := by
  let B := rational_solver.choose
  obtain ⟨s,x,q,y,c,l⟩ := source_spec (fromSolver B.oracle.simplex) (bridge B.oracle)
    (Tariff.Finite.relay (bridge_rational (pair_law rational_solver.choose_spec))) u I p e m
  exact ⟨s,x,q,y,c,l,viaLP_ordinary B u I⟩

end FixedPoint.Review
