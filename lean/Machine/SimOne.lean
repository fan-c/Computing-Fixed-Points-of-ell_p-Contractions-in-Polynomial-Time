import Machine.SimStages
import Machine.SimAudit
import Machine.SimReturn

namespace FixedPoint.Online.Proof

variable {S : Type} {p : Env S} {a b : Point S} {t l : List Frame}
  {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ}

def Good (F : (Fin d → ℝ) → Fin d → ℝ) (a : Point S) :=
  ∀ q ∈ a.past, Check.Legit F q

theorem Path.good (h : Path p t a l b) (law : Honest d F p.o) (u : Good F a) : Good F b := by
  induction h with
  | refl => exact u
  | internal _ e _ _ ih =>
    apply ih
    unfold Good
    rw [e];exact u
  | external _ _ _ _ ih => exact ih (List.forall_mem_cons.mpr ⟨law _ _,u⟩)

theorem Runs.good {c : C} (h : Runs p c a b) (law : Honest d F p.o)
    (u : Good F a) : Good F b := (h []).good law u

theorem Front.good {cs : List C} (h : Front p cs a b) (law : Honest d F p.o)
    (u : Good F a) : Good F b := (h [] []).good law u

theorem Safe.firstRun {c : C} {cs : List C} (h : Runs p c a b)
    (k : Safe p (.exec (block cs)::t) b) : Safe p (.exec (block (c::cs))::t) a :=
  .cons ((h _).close k)

theorem output {x : List ℚ} {s : Source} {w : ℕ} (view : s.on a.mem x)
    (dim : val a.mem (r "d") = (d:ℚ)) (length : x.length = d) (space : d ≤ p.K)
    (width : w ≤ p.W) (words : ∀ i : Fin d, Bits.Short w (Check.vector d x i))
    (auditOK : audit p.x a.past x) : Safe p (.exec (copyOut s.read)::t) a := by
  refine return_safe view (by rw [length];exact dim) (length.le.trans space) ?_ auditOK
  intro j
  exact fits (words ⟨j,length ▸ j.isLt⟩) width

namespace Walk
noncomputable section
open One One.Paper Bits.Signed Tariff.Signed.Tape
open Signed (x)
variable [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {i r₀ : ℕ} {w : Fin p.x.d → Raw}

def screening : List C := [
  set "hit" 0,set "kept" 0,
  times "j" (r "d") (block [put "lo" (r "j") 1,put "hi" (r "j") 0]),
  times "a" (r "size") (onlyIf (le (r "cutoff") (Signed.mass (r "a"))) (block [
    inc "kept" 1,Signed.physical (r "a") "old",set "norm" 0,
    times "j" (r "d") (block [
      inc "norm" (mag ((1-(r "gamma"))*ans (r "j")-x (r "a") (r "j"))),
      put "lo" (r "j") (lo (at₁ "lo" (r "j")) (x (r "a") (r "j"))),
      put "hi" (r "j") (hi (at₁ "hi" (r "j")) (x (r "a") (r "j")))]),
    onlyIf (both (eq (r "hit") 0) (le (r "norm") ((r "eps")/2+2*(r "d")/(r "grid"))))
      (block [set "hit" 1,set "winner" (r "a")]) ]))]
def keepTest := lt 0 (r "kept")
def hitBranch := onlyIf (r "hit") (copyOut (Source.signed 0).read)
def epochCode := block [Signed.initCloud,Signed.homotopy,Signed.screen,Signed.doubleIntervals]

abbrev Bundle (P : One.Input (Fin p.x.d)) (w : Fin p.x.d → Raw) :=
  Group (Oper (p:=p) P w) (plan P)
def goodAt (g : Bundle (p:=p) P w) (k : g.c.A) :=
  let Y := (device P p.x.snap).feed
  One.dist₁ (Y.Y (g.x k)) (g.x k) ≤ P.τ₀ + 2*Y.e

/-- Screen comparison and output array values before either branch.
All outcomes of the comparison are allowed. -/
structure Seen (g : Bundle (p:=p) P w) (a : Point S) : Prop where
  dim : val a.mem (r "d") = p.x.d
  count : val a.mem (r "kept") = Fintype.card g.c.A
  detects : ∀ k, goodAt (p:=p) g k → val a.mem (r "hit") = 1
  selected : val a.mem (r "hit") = 1 →
    ∃ k, goodAt (p:=p) g k ∧ ∃ row y q, y.length = p.x.d ∧
      Check.vector p.x.d y = g.x k ∧ (Source.signed row).on a.mem y ∧ q ∈ a.past ∧
      Check.matchesAt (plan P).bits p.x.d p.x.snap y q

theorem keep {g : Bundle (p:=p) P w} (obs : Seen (p:=p) g a) :
    val a.mem keepTest = 1 := by
  change (if (0:ℚ) < val a.mem (r "kept") then (1:ℚ) else 0) = 1
  rw [obs.count,if_pos (by exact_mod_cast inhabited g.c.μ)]

theorem won (size : Fits (p:=p) P r₀) (hp : p.x.p = 1) (he : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w i) {g : Bundle (p:=p) P w}
    (obs : Seen (p:=p) g a) (legal : Good P.F a) (hit : val a.mem (r "hit") = 1) :
    Safe p (.exec hitBranch::t) a := by
  obtain ⟨k,passed,row,y,q,len,id,view,m,packet⟩ := obs.selected hit
  have cube := g.cube k
  have accepted := signed_audit P hp he len (id.symm ▸ cube) m (legal q m) packet
    (by rw [id];exact passed)
  refine .yes hit (output (s:=.signed row) view obs.dim len (Nat.le_of_succ_le (covers size).1)
    (covers size).2.2.2.2 ?_ accepted)
  intro j
  rw [id]
  obtain ⟨D,d,u,v,f⟩ := enlarged (stock.short j) stock.live.time
  exact (f _ (g.grid k)).short d u
    (v.trans (Bits.grow (Nat.mul_le_mul_right _ stock.live.time))) (cube j)

def screenedGroup (s : Layer (p:=p) P w (plan P).K) : Bundle (p:=p) P w :=
  trim _ _ s rfl (device P p.x.snap).feed.safe

structure LocalAxes (R : Layout p P) where
  boxed : ℕ → ∀ w, Bundle (p:=p) P w → Point S → Prop
  setup : ∀ b, ∃ v, Runs p Signed.setup (seed p b) v ∧
    val v.mem (r "rounds") = rounds P ∧ R.axis 0 (fun _ => Raw.start) v
  inspect : ∀ i w s a, Stock P w i → R.slot i w (plan P).K s a →
    let g := screenedGroup (p:=p) s
    ∃ v, Front p screening a v ∧ Seen (p:=p) g v ∧ boxed i w g v
  update : ∀ i w g a, Stock P w i → boxed i w g a → g.missed →
    ∃ v, Runs p Signed.doubleIntervals a v ∧ R.axis (i+1) (next w g.box) v

variable {R : Layout p P}
theorem epochs (core : LocalWalk R) (axes : LocalAxes R)
    (law : BasicLaw p.o) (maps : MapLaw P.F p.o)
    (size : Fits (p:=p) P r₀) (hp : p.x.p = 1) (he : (p.x.eps:ℝ) = P.ε)
    (fuel : ℕ) (sum : i+fuel = rounds P) (stock : Stock P w i)
    (h : R.axis i w a) (legal : Good P.F a) :
    Safe p (.iter "epoch" i fuel 1 epochCode::t) a := by
  induction fuel generalizing i w a with
  | zero => have := stock.live.time;omega
  | succ n ih =>
    obtain ⟨u,v,k,l,s,m⟩ := all_stages core law size he stock h
    obtain ⟨b,f,obs,boxed⟩ := axes.inspect _ _ _ _ stock m
    have gu : Good P.F (a.set "epoch" i) := legal
    have history := f.good maps.trueMap (l.good maps.trueMap (k.good maps.trueMap gu))
    let g := screenedGroup (p:=p) s
    apply Safe.tick
    apply Safe.firstRun k
    apply Safe.firstRun l
    apply Safe.cons
    apply Safe.pre (ys:=[.guard keepTest,hitBranch]) f
    apply Safe.cons
    apply Safe.guard (keep obs)
    apply Safe.cons
    by_cases hit : val b.mem (r "hit") = 1
    · exact won size hp he stock obs history hit
    have miss : g.missed := fun j => lt_of_not_ge fun z => hit (obs.detects j z)
    obtain ⟨c,more,after⟩ := axes.update _ _ _ _ stock boxed miss
    have tail := ih (a:=c) (i:=i+1) (by omega) (stock.after g miss) after
      (more.good maps.trueMap history)
    exact .no hit (.skip (.skip (.firstRun more (.skip tail))))

def simulationOne (core : LocalWalk R) (axes : LocalAxes R)
    (law : BasicLaw p.o) (maps : MapLaw P.F p.o)
    (size : Fits (p:=p) P r₀) (hp : p.x.p = 1) (he : (p.x.eps:ℝ) = P.ε) (b : S) :
    Simulation p.K p.W p.x p.o b := by
  apply simulation p
  obtain ⟨a,k,l,m⟩ := axes.setup b
  have stock : Stock P (fun _ => Raw.start) 0 :=
    ⟨uniformLive P,fun _ => ⟨1,Bits.Signed.first,by simp⟩,
      fun _ _ h => by simp [Raw.start,Axis.start] at h⟩
  apply boot_signed p b hp
  apply Safe.firstRun k
  apply Safe.cons
  apply Safe.enter _ (covers size).2.1
  · exact epochs core axes law maps size hp he _ (Nat.zero_add _) stock m
      (k.good maps.trueMap (by simp [Good,seed]))
  · rw [l,Nat.floor_natCast]

end
end Walk
end FixedPoint.Online.Proof
