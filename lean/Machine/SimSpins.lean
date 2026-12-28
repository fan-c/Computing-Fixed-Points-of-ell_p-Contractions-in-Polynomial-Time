import Machine.SimBang

namespace FixedPoint.Online.Proof.Games.Bang
open RatGame.Flip
open Online.Finite (omegaAt unit chi)
variable {H L : Type} [Fintype H] [Nonempty H] [Fintype L] [DecidableEq L]
  {S : Type} {p : Env S} {a : Point S} {T : ℝ} {ξ : L → H → ℝ}

def spin : C := block [
    Online.Finite.weights,set "again" 0,
    times "j" (r "d") (times "i" ((r "N")-1) (block [
      set "e" ((r "i")+1),
      onlyIf (both (eq (r "again") 0) (lt 0 (at₂ "rowNorm" (r "j") (r "e")))) (block [
        set "projection" 0,
        times "u" (r "hyps") (inc "projection" (omegaAt (r "u")*unit (r "u") (r "j") (r "e"))),
        onlyIf (le (mag (r "projection")) (2/3))
          (block [put₂ "chi" (r "j") (r "e") (-chi (r "j") (r "e")),set "again" 1])])]))]

def flipLoop := C.loop "spin" (r "flips") (r "again") spin
def clear := eq (r "again") 0

abbrev Tracks (L S : Type) := (L → Bool) → Point S → Prop

/-- A local scan can clear the flag iff there is no eligible index.
On a flip it changes only the indicated mathematical sign. -/
def Scan (p : Env S) (T : ℝ) (ξ : L → H → ℝ) (seen ready : Tracks L S) :=
  ∀ i, i < flipBudget (Fintype.card H) T → ∀ χ a, seen χ a →
    val a.mem (r "again") = 1 →
    ∃ b, Runs p spin (a.set "spin" i) b ∧ b.backend = a.backend ∧
      ((val b.mem (r "again") = 0 ∧ (∀ e, ¬ Eligible T ξ χ e) ∧ ready χ b) ∨
       (val b.mem (r "again") = 1 ∧ ∃ e, Eligible T ξ χ e ∧ seen (RatGame.Flip.flip χ e) b))

variable {seen ready : Tracks L S}

theorem stops {χ : L → Bool} {n : ℕ} (size : (Fintype.card L : ℝ) ≤ T)
    (length : ⌊val a.mem (r "flips")⌋₊ = n) (lim : n = flipBudget (Fintype.card H) T)
    (space : n ≤ p.K) (init : seen χ a) (on : val a.mem (r "again") = 1)
    (scan : Scan p T ξ seen ready) :
    ∃ y b, Runs p flipLoop a b ∧ b.backend = a.backend ∧ val b.mem (r "again") = 0 ∧
      (∀ e, ¬ Eligible T ξ y e) ∧ ready y b := by
  have go (fuel i : ℕ) (count : i+fuel=n) (x : L → Bool) (u : Point S)
      (active : seen x u) (next : val u.mem (r "again") = 1)
      (gain : Fintype.card H * (4*T^2) + (i:ℝ)*(4/3) ≤ energy (W T ξ x)) :
      ∃ y b, (∀ t, Path p (.iter "spin" i fuel (r "again") spin::t) u t b) ∧
        b.backend = u.backend ∧ val b.mem (r "again") = 0 ∧
        (∀ e, ¬ Eligible T ξ y e) ∧ ready y b := by
    induction fuel generalizing i x u with
    | zero =>
      rw [Nat.add_zero,lim,flipBudget] at count
      rw [count] at gain
      push_cast at gain
      have top := energy_upper size ξ x
      have floor := Nat.lt_floor_add_one (9*(Fintype.card H:ℝ)*T^2)
      exfalso;linarith
    | succ fuel ih =>
      obtain ⟨b,run,back,h⟩ := scan i (by omega) x u active next
      have inc (t : List Frame) :
          Path p (.iter "spin" i (fuel+1) (r "again") spin::t) u
            (.iter "spin" (i+1) fuel (r "again") spin::t) b := by
        have v : val (push u.mem ⟨"spin",0,0,0⟩ i) (r "again") = 1 := next
        exact .internal (b:=u.set "spin" i)
          (by simp [Point.cursor,step,dispatch,v,Point.set,Point.write]) rfl rfl (run _)
      rcases h with done|⟨yes,e,can,valid⟩
      · refine ⟨x,b,fun t => (inc t).join ?_,back,done⟩
        cases fuel with
        | zero => exact .internal rfl rfl rfl .refl
        | succ j =>
          have v : val (push b.mem ⟨"spin",0,0,0⟩ (i+1)) (r "again") = 0 := done.1
          exact .internal (by simp [Point.cursor,step,dispatch,v]) rfl rfl .refl
      · obtain ⟨y,c,path,state,more⟩ :=
          ih (i+1) (by omega) (RatGame.Flip.flip x e) b valid yes
            (by rw [Nat.cast_succ];linarith [flip_gain can])
        exact ⟨y,c,fun t => (inc t).join (path t),state.trans back,more⟩
  obtain ⟨y,b,path,h⟩ := go n 0 (by simp) χ a init on (by simpa using energy_lower size ξ χ)
  exact ⟨y,b,fun t => .internal (by simp [Point.cursor,step,dispatch,flipLoop,length,space])
    rfl rfl (path t),h⟩

theorem bang {χ : L → Bool} (size : (Fintype.card L:ℝ) ≤ T)
    (length : val a.mem (r "flips") = (flipBudget (Fintype.card H) T:ℚ))
    (space : flipBudget (Fintype.card H) T ≤ p.K)
    (init : seen χ (a.set "again" 1)) (scan : Scan p T ξ seen ready) :
    ∃ y b, Runs p Online.Finite.bang a b ∧ b.backend = a.backend ∧
      (∀ e, ¬ Eligible T ξ y e) ∧ ready y b := by
  have start : Runs p (set "again" 1) a (a.set "again" 1) :=
    .set rfl (by norm_num [bitsOK,show Nat.log2 1 = 0 from rfl])
  have len : ⌊val (a.set "again" 1).mem (r "flips")⌋₊ = flipBudget (Fintype.card H) T := by
    change ⌊val a.mem (r "flips")⌋₊ = _
    rw [length,Nat.floor_natCast]
  obtain ⟨y,b,run,k,zero,h⟩ := stops size len rfl space init rfl scan
  have test : val b.mem clear = 1 := by
    change (if val b.mem (r "again") = 0 then (1:ℚ) else 0) = 1
    simp [zero]
  exact ⟨y,b,start.cons (run.cons (Runs.cons (.guard test) Runs.skip)),k,h⟩

end FixedPoint.Online.Proof.Games.Bang
