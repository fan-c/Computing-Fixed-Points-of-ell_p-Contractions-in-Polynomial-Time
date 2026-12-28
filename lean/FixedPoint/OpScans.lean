import FixedPoint.OpModel

noncomputable section
open Finset
namespace FixedPoint.Tariff.Can

variable {b : Size} {R : Ports} {k l : ℕ} {x : ℝ} {I : Type}

def attach {y : ℝ} (a : Can b R k y) (f : Can b R l x) :
    Can b R (max k l+2) x := by
  have h := (a.eq a).choose (fun _ => f) (fun _ => f)
  exact h.up (by omega)

def flip {p : Prop} (t : Can b R k (flag p)) : Can b R (k+1) (flag (¬p)) := by
  by_cases h : p <;> simpa [flag,h] using (one.sub t)

def dif {p : Prop} [Decidable p] {a : p → ℝ} {c : ¬p → ℝ}
    (q : Can b R k (flag p)) (u : ∀ h, Can b R l (a h)) (v : ∀ h, Can b R l (c h)) :
    Can b R (max k l+1) (if h : p then a h else c h) :=
  q.choose (fun h => by rw [dif_pos h];exact u h)
    (fun h => by rw [dif_neg h];exact v h)

theorem scan_bound (b : Size) {n : ℕ} (m : n ≤ b.H) (k l : ℕ) :
    b.H^l+n*(b.H^k+1) ≤ b.H^(max k l+2) := by
  have g := b.grow (le_max_left k l)
  have h := b.grow (le_max_right k l)
  have a := b.pad (max k l)
  have d := pow_pos b.pos (max k l)
  have u : b.H^k+1 ≤ b.H^(max k l+1) := by omega
  have v := Nat.mul_le_mul m (show b.H^k+1 ≤ 2*b.H^(max k l) by omega)
  rw [mul_left_comm,← pow_succ'] at v
  apply le_trans _ (b.pad (max k l+1))
  omega

def first {p : I → Prop} [DecidablePred p] [Fintype I] (h : ∃ i, p i)
    (m : Fintype.card I ≤ b.H) (u : ∀ i, Can b R k (flag (p i)))
    (f : {i // p i} → ℝ) (v : ∀ i, Can b R l (f i)) :
    Can b R (max k l+2) (f (Scan.first p h)) := by
  have fold (a : List I) (e : ∃ i ∈ a, p i) :
      Steps b R (f (Scan.firstOn p a e)) (b.H^l+a.length*(b.H^k+1)) := by
    induction a with
    | nil => simp at e
    | cons i a ih =>
      rw [Scan.firstOn,List.length_cons,Nat.succ_mul]
      apply Steps.pad (n := b.H^k + (b.H^l+a.length*(b.H^k+1)) + 1)
      · apply Steps.branch (u i)
        · intro q
          rw [dif_pos q]
          exact Steps.pad (v _) (Nat.le_add_right _ _)
        · intro q
          rw [dif_neg q]
          exact ih _
      · omega
  unfold Scan.first
  apply Steps.pad (fold _ _)
  exact scan_bound _ (by simpa using m) _ _

def winner [Fintype I] (m : Fintype.card I ≤ b.H)
    (f : I → ℝ) (u : ∀ i, Can b R k (f i))
    (g : I → ℝ) (v : ∀ i, Can b R l (g i))
    (a : List I) (e : a.length ≤ Fintype.card I) (i : I) :
    Can b R (max (k+1) l+2) (g (One.Machine.scan f i a)) := by
  have fold (a : List I) (i : I) :
      Steps b R (g (One.Machine.scan f i a)) (b.H^l+a.length*(b.H^(k+1)+1)) := by
    induction a generalizing i with
    | nil => simpa only [One.Machine.scan,List.length_nil,zero_mul,add_zero] using (show Steps b R _ _ from v i)
    | cons j a ih =>
      rw [One.Machine.scan,List.length_cons,Nat.succ_mul]
      have t : Can b R (k+1) (flag (f j ≤ f i)) := by simpa using (u j).le (u i)
      apply Steps.pad (n := b.H^(k+1)+(b.H^l+a.length*(b.H^(k+1)+1))+1)
      · apply Steps.branch t
        · intro h;rw [if_pos h];exact ih _
        · intro h;rw [if_neg h];exact ih _
      · omega
  exact Steps.pad (fold a i) (scan_bound _ (e.trans m) _ _)

def argmin [Fintype I] [Nonempty I] (m : Fintype.card I ≤ b.H)
    (f : I → ℝ) (u : ∀ i, Can b R k (f i)) (g : I → ℝ)
    (v : ∀ i, Can b R l (g i)) :
    Can b R (max (k+1) l+2) (g (Scan.minimum f).val) :=
  winner m f u g v univ.toList (by simp) _

def minLaw [Fintype I] (m : Fintype.card I ≤ b.H) (μ : Law I)
    (f : I → ℝ) (u : ∀ i, Can b R k (f i)) (g : I → ℝ)
    (v : ∀ i, Can b R l (g i)) :
    Can b R (max (k+1) l+2) (g (One.Machine.minimum μ f).val) :=
  winner m f u g v univ.toList (by simp) _

def avg [Fintype I] (m : Fintype.card I ≤ b.H) {μ : Law I} {f : I → ℝ}
    (u : ∀ i, Can b R k (μ.w i)) (v : ∀ i, Can b R l (f i)) :
    Can b R (max k l+3) (μ.avg f) :=
  total m (fun i => (u i).mul (v i))

end FixedPoint.Tariff.Can
