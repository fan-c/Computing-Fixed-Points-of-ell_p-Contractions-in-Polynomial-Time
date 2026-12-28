import Machine.MTLoop

namespace FixedPoint.Binary

variable {I J A B : Type} [Form A] [Form B] {u : I → Tree} {f g : I → A} {p : I → Bool}


theorem Iteration.solve {X : Type} (D : Iteration X) (init : I → X) (out : X → A)
    (boot : Computes u (fun i => D.pack (init i)))
    (h : Low (width u) (fun i => D.rank (init i)))
    (l : Low (width u) (fun i => D.space (init i)))
    (stable : ∀ x, out (D.step x) = out x.val)
    (finish : Has (fun x : {x // D.on x = false} => D.pack x) (fun x => out x)) :
    Has u (fun i => out (init i)) := by
  have inv (m : ℕ) (x : X) (hm : D.rank x ≤ m) : out (D.last x) = out x := by
    induction m generalizing x with
    | zero =>
      have a : D.on x = false := Bool.eq_false_iff.mpr fun h₀ =>
        (Nat.not_lt_zero _ ((D.faster ⟨x,h₀⟩).trans_le hm))
      rw [D.lastOff x a]
    | succ n ih =>
      cases a : D.on x with
      | false => rw [D.lastOff x a]
      | true =>
        rw [D.lastOn x a,ih _ (Nat.le_of_lt_succ ((D.faster ⟨x,a⟩).trans_le hm))]
        exact stable ⟨x,a⟩
  obtain ⟨c,m,b,k⟩ := boot
  obtain ⟨d,e,r,p⟩ := D.run
  have z : Computes u (fun i => D.pack (D.last (init i))) :=
    ⟨c ;;ₜ d,_,b.add ((h.add (.const _ 2)).mul (fee_low l e r)),
      fun i t => (k i t).thenRun (p (init i) t)⟩
  exact z.trans (finish.reindex (fun i => D.last (init i)) |>.congr
    fun i => inv _ _ (le_refl _)).code

theorem iterate {X : Type} (init : I → X) (pack : X → B) (on : X → Bool)
    (step : {x // on x = true} → X) (rank space : X → ℕ) (out : X → A)
    (boot : Has u (fun i => pack (init i)))
    (h : Low (width u) (fun i => rank (init i)))
    (l : Low (width u) (fun i => space (init i)))
    (fits : ∀ x, mass (pack x) ≤ space x)
    (faster : ∀ x, rank (step x) < rank x.val)
    (smaller : ∀ x, space (step x) ≤ space x.val)
    (probe : Has (fun x => form (pack x)) on)
    (advance : Has (fun x => form (pack x.val)) (fun x => pack (step x)))
    (stable : ∀ x, out (step x) = out x.val)
    (finish : Has (fun x : {x // on x = false} => form (pack x)) (fun x => out x)) :
    Has u (fun i => out (init i)) :=
  Iteration.solve ⟨fun x => form (pack x),on,step,rank,space,fits,faster,smaller,probe,advance⟩
    init out boot h l stable finish

theorem Has.nonempty {xs : I → List A} (h : Has u xs) :
    Has u (fun i => !(xs i).isEmpty) :=
  h.tag.congr fun i => by cases xs i <;> rfl

theorem Has.split {xs : I → List A} (h : Has u xs) (n : ∀ i, xs i ≠ []) :
    Has u (fun i => ((xs i).head (n i),(xs i).tail)) := by
  apply h.cast
  intro i
  suffices ∀ (l : List A) (h : l ≠ []), form l = form (l.head h,l.tail) from this _ _
  rintro (_|⟨a,l⟩) h
  · contradiction
  · rfl

theorem Has.lengthLow {xs : I → List A} (h : Has u xs) :
    Low (width u) (fun i => (xs i).length) := h.small.mono fun _ => length_mass _

end FixedPoint.Binary
