import Machine.MTUnwind

namespace FixedPoint.Binary


abbrev Adder := ℕ × ℕ × Bool × Word

def carry (sub a b c : Bool) : Bool :=
  if sub then decide (a.toNat < b.toNat+c.toNat)
  else decide (2 ≤ a.toNat+b.toNat+c.toNat)

def digit (a b c : Bool) := (a ^^ b) ^^ c

def total (sub : Bool) (a b : ℕ) (c : Bool) : ℤ :=
  if sub then (a:ℤ) - b - c.toNat else (a:ℤ) + b + c.toNat

theorem carry_law (s : Bool) (a b : ℕ) (c : Bool) :
    total s a b c = 2 * total s a.div2 b.div2 (carry s a.bodd b.bodd c) +
      (digit a.bodd b.bodd c).toNat := by
  have A := Nat.bodd_add_div2 a
  have B := Nat.bodd_add_div2 b
  generalize a.bodd = e at *
  generalize b.bodd = f at *
  cases s <;> cases c <;> cases e <;> cases f <;>
    simp [total,carry,digit] at * <;> omega

def appZ (w : Word) (z : ℤ) := if z < 0 then 0 else unwind w z.toNat

theorem appZ_step (w : Word) (z : ℤ) (p : Bool) :
    appZ (p::w) z = appZ w (2*z+p.toNat) := by
  by_cases h : z < 0
  · unfold appZ
    rw [if_pos h,if_pos (by cases p <;> simp <;> omega)]
  have k : 0 ≤ 2*z+p.toNat := by omega
  rw [appZ,appZ,if_neg h,if_neg (not_lt.mpr k)]
  have g : Nat.bit p z.toNat = (2*z+p.toNat).toNat := by
    cases p <;> simp [Nat.bit] <;> omega
  rw [← g];rfl

def addStep (s : Bool) (x : Adder) : Adder :=
  (x.1.div2,x.2.1.div2,carry s x.1.bodd x.2.1.bodd x.2.2.1,
    digit x.1.bodd x.2.1.bodd x.2.2.1 :: x.2.2.2)
def addOut (s : Bool) (x : Adder) :=
  appZ x.2.2.2 (total s x.1 x.2.1 x.2.2.1)

theorem add_stable (s : Bool) (x : Adder) : addOut s (addStep s x) = addOut s x := by
  simp only [addOut,addStep,appZ_step,← carry_law]

theorem add_fits (x : Adder) :
    mass x ≤ 4*(x.1.size+x.2.1.size+x.2.2.2.length)+9 := by
  simp only [mass_prod]
  have := mass_nat x.1
  have := mass_nat x.2.1
  have := mass_bool x.2.2.1
  have := mass_word x.2.2.2
  omega

theorem add_end (s c : Bool) (w : Word) :
    addOut s (0,0,c,w) =
      if s && c then 0 else unwind w c.toNat := by
  cases s <;> cases c <;> rfl

end FixedPoint.Binary
