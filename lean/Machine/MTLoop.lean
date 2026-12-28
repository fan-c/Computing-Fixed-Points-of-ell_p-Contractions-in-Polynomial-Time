import Machine.MTChoices

namespace FixedPoint.Binary

variable {I J A B : Type} [Form A] [Form B] {u : I → Tree} {f g : I → A} {p : I → Bool}


def checkTop (c : Cmd) := duplicate ;;ₜ c
def repeatTop (c d : Cmd) := Cmd.loop test (dropTrue ;;ₜ d ;;ₜ checkTop c)

def fee (s e d : ℕ) := 12*s+6+(s+2)^e+(s+2)^d+10

theorem fee_low {s f : I → ℕ} (h : Low s f) (e d : ℕ) : Low s (fun i => fee (f i) e d) :=
  let t := h.add (.const _ 2)
  (((((Low.const s 12).mul h).add (.const _ 6)).add (t.pow e)).add (t.pow d)).add (.const _ 10)

/-- The step is required only at active states. The index type X is a
proof device and may contain redundant information, never read by a head. -/
structure Iteration (X : Type) where
  pack : X → Tree
  on : X → Bool
  step : {x // on x = true} → X
  rank : X → ℕ
  space : X → ℕ
  fits : ∀ x, (pack x).size ≤ space x
  faster : ∀ x, rank (step x) < rank x.val
  smaller : ∀ x, space (step x) ≤ space x.val
  probe : Has pack on
  advance : Computes (fun x => pack x.val) (fun x => pack (step x))

variable {X : Type} (D : Iteration X)

def Iteration.last (x : X) : {x // D.on x = false} :=
  if h : D.on x = true then last (D.step ⟨x,h⟩) else ⟨x,by simpa using h⟩
termination_by D.rank x
decreasing_by exact D.faster _

theorem Iteration.lastOff (x : X) (h : D.on x = false) : (D.last x).val = x := by
  rw [Iteration.last,dif_neg (by simp [h])]

theorem Iteration.lastOn (x : X) (h : D.on x = true) :
    D.last x = D.last (D.step ⟨x,h⟩) := by rw [Iteration.last,dif_pos h]

theorem Iteration.run :
    ∃ (c : Cmd) (e d : ℕ), ∀ x z, Go c (fresh ((D.pack x).bits++z))
      (fresh ((D.pack (D.last x)).bits++z)) ((D.rank x+2)*fee (D.space x) e d) := by
  obtain ⟨c,e,h⟩ := D.probe.code.limit
  obtain ⟨d,r,l⟩ := D.advance.limit
  have probe (x : X) (z : Word) (s : ℕ) (hs : (D.pack x).size ≤ s) :
      Go (checkTop c) (fresh ((D.pack x).bits++z))
        (fresh ((form (D.on x)).bits ++ ((D.pack x).bits++z))) (12*s+6+(s+2)^e) := by
    have b : (width D.pack x+2)^e ≤ (s+2)^e := Nat.pow_le_pow_left (Nat.add_le_add_right hs _) _
    exact ((copyTop (D.pack x) z).thenRun (h x _)).up (by omega)
  have lp (z : Word) (s m : ℕ) (x : X) (hs : D.space x ≤ s) (hm : D.rank x ≤ m) :
      Go (repeatTop c d)
        (fresh ((form (D.on x)).bits ++ ((D.pack x).bits++z)))
        (fresh ((form false).bits ++ ((D.pack (D.last x)).bits++z))) (m*fee s e r+1) := by
    induction m generalizing x with
    | zero =>
      have a : D.on x = false := Bool.eq_false_iff.mpr fun h₀ =>
        (Nat.not_lt_zero _ ((D.faster ⟨x,h₀⟩).trans_le hm))
      rw [a,D.lastOff x a,Nat.zero_mul]
      exact .done rfl
    | succ m ih =>
      cases a : D.on x with
      | false => rw [D.lastOff x a];exact (Exec.done (p:=test) rfl).up (by omega)
      | true =>
        let y : {x // D.on x = true} := ⟨x,a⟩
        have k := (D.smaller y).trans hs
        have g := (D.faster y).trans_le hm
        have v := probe (D.step y) z s ((D.fits _).trans k)
        have w : Go d (fresh ((D.pack x).bits++z)) (fresh ((D.pack (D.step y)).bits++z))
            ((s+2)^r) :=
          (l y z).up (Nat.pow_le_pow_left (Nat.add_le_add_right ((D.fits x).trans hs) _) _)
        rw [D.lastOn x a]
        refine Exec.up (Exec.tick (l:=[]) (r:=[]) (p:=test) rfl
          ((stripTrue _).thenRun (w.thenRun v)) (ih _ k (Nat.le_of_lt_succ g))) ?_
        rw [Nat.succ_mul m (fee s e r)]
        unfold fee
        omega
  refine ⟨checkTop c ;;ₜ repeatTop c d ;;ₜ pop,e,r,fun x z => ?_⟩
  apply Exec.up ((probe x z _ (D.fits x)).thenRun
    ((lp z _ _ x (le_refl _) (le_refl _)).thenRun (stripFalse _)))
  rw [Nat.add_mul]
  unfold fee
  omega

end FixedPoint.Binary
