import Machine.SimSizes

namespace FixedPoint.Online.Proof
variable {S : Type} {p : Env S} {a b : Point S} {c : C} {e : E} {n : ℕ}

theorem Runs.guard (h : val a.mem e = 1) : Runs p (.guard e) a a :=
  fun _ => .internal (by simp [Point.cursor,step,dispatch,h]) rfl rfl .refl

/-- A loop invariant may carry a different mathematical witness at
each iteration, even when the service breaks ties adaptively. -/
theorem iterate {s : String} {R : ℕ → Point S → Prop}
    (count : ⌊val a.mem e⌋₊ = n) (small : n ≤ p.K) (init : R 0 a)
    (body : ∀ i, i < n → ∀ u, R i u → ∃ v, Runs p c (u.set s i) v ∧ R (i+1) v) :
    ∃ v, Runs p (times s e c) a v ∧ R n v := by
  have go (rem i : ℕ) (eq : i+rem=n) (u : Point S) (h : R i u) :
      ∃ v, (∀ t, Path p (.iter s i rem 1 c::t) u t v) ∧ R n v := by
    induction rem generalizing i u with
    | zero =>
      rw [Nat.add_zero] at eq
      subst i
      exact ⟨u,fun _ => .internal rfl rfl rfl .refl,h⟩
    | succ rem ih =>
      obtain ⟨w,k,j⟩ := body i (by omega) u h
      obtain ⟨v,l,m⟩ := ih (i+1) (by omega) _ j
      exact ⟨v,fun t => .internal (b:=u.set s i) rfl rfl rfl ((k _).join (l t)),m⟩
  obtain ⟨v,k,m⟩ := go n 0 (by simp) _ init
  exact ⟨v,fun t => .internal (by simp [times,step,dispatch,Point.cursor,count,small])
    rfl rfl (k t),m⟩

/-- Run precisely the commands before a specified boundary in a block. -/
def Front (p : Env S) (xs : List C) (a b : Point S) :=
  ∀ (ys : List C) t, Path p (.exec (block (xs++ys))::t) a (.exec (block ys)::t) b

theorem Front.nil : Front p [] a a := fun _ _ => .refl

theorem Front.cons {d : Point S} {cs : List C} (h : Runs p c a b) (k : Front p cs b d) :
    Front p (c::cs) a d := fun ys t => .internal rfl rfl rfl ((h _).join (k ys t))

theorem Front.append {d : Point S} {cs ys : List C} (h : Front p cs a b) (k : Front p ys b d) :
    Front p (cs++ys) a d := by
  intro zs t
  rw [List.append_assoc]
  exact (h _ _).join (k zs t)

theorem Front.blockRun {cs : List C} (h : Front p cs a b) : Runs p (block cs) a b := by
  intro t
  have m := h [] t
  rw [List.append_nil] at m
  exact m.join (Runs.skip t)

theorem Safe.pre {cs ys : List C} {t : List Frame} (h : Front p cs a b)
    (k : Safe p (.exec (block ys)::t) b) :
    Safe p (.exec (block (cs++ys))::t) a := (h ys t).close k

theorem Safe.guard {t : List Frame} (h : val a.mem e = 1) (k : Safe p t a) :
    Safe p (.exec (.guard e)::t) a := ((Runs.guard h) _).close k

theorem boot_p (p : Env S) (b : S) : val (seed p b).mem (r "p") = p.x.p := rfl

theorem boot_signed (p : Env S) (b : S) (hp : p.x.p = 1)
    (g : Safe p [.exec Signed.program] (seed p b)) :
    Safe p [.exec solver] (seed p b) := by
  apply Safe.yes _ g
  change (if val (seed p b).mem (r "p") = 1 then (1:ℚ) else 0) = 1
  simp [boot_p,hp]

theorem boot_finite (p : Env S) (b : S) (hp : p.x.p ≠ 1)
    (g : Safe p [.exec Finite.program] (seed p b)) :
    Safe p [.exec solver] (seed p b) := by
  apply Safe.no _ g
  change (if val (seed p b).mem (r "p") = 1 then (1:ℚ) else 0) ≠ 1
  simp [boot_p,hp]

theorem inhabited {I : Type} [Fintype I] (μ : Law I) : 0 < Fintype.card I := by
  obtain ⟨i,_⟩ := μ.exists_le (fun _ => 0)
  exact Fintype.card_pos_iff.mpr ⟨i⟩

end FixedPoint.Online.Proof
