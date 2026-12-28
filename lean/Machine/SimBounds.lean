import Machine.SimPower

noncomputable section
namespace FixedPoint.Online.Proof.ScaleUp
open One.Paper

structure SignedCase where
  x : Input
  [pos : NeZero x.d]
  P : One.Input (Fin x.d)
  eps : (x.eps:ℝ) = P.ε

attribute [instance] SignedCase.pos

def hw (d m : ℕ) :=
  let k := 32768*d^3*m^3
  1024+8*(d+m+k+(3*d*m+1)+(4+k+k+m)+One.poolLimit d+1)

def sw (i d m t k : ℕ) :=
  let p := 16384*d^2*m^2
  i+(2*(t*(p+(t+3)*(t+1))+t)+p+k)

theorem majorHW {α : Type} {x : α → Input} {a b : α → ℕ} (d : Major x a) (m : Major x b) :
    Major x (fun u => hw (a u) (b u)) := by
  have k := ((const 32768).mul (d.pow 3)).mul (m.pow 3)
  have n := (((const 3).mul d).mul m).add (const 1)
  have q := (((const 4).add k).add k).add m
  have pool := ((const 2).mul d).mul (d.add (const 1))
  unfold hw One.poolLimit
  exact (const 1024).add ((const 8).mul ((((((d.add m).add k).add n).add q).add pool).add (const 1)))

theorem majorSW {α : Type} {x : α → Input} {a b c e : α → ℕ} (d : Major x a) (m : Major x b)
    (n : Major x c) (k : Major x e) :
    Major x (fun u => sw (digits (x u)) (a u) (b u) (c u) (e u)) := by
  have pitch := ((const 16384).mul (d.pow 2)).mul (m.pow 2)
  have bump := pitch.add ((n.add (const 3)).mul (n.add (const 1)))
  unfold sw
  exact words.add ((((const 2).mul ((n.mul bump).add n)).add pitch).add k)

theorem sd : Major SignedCase.x (fun a => Fintype.card (Fin a.x.d)) := by
  simp only [Fintype.card_fin];exact dim

theorem sm : Major SignedCase.x (fun a => (plan a.P).Λ) :=
  (((const 7).add ((const 2).mul length)).add ((const 2).mul words)).lower
    fun a => signed_exp a.P a.eps

theorem signedH : Major SignedCase.x (fun a => (Tariff.Signed.capacity a.P).H) :=
  (majorHW sd sm).lower fun a => Tariff.Signed.size_bound a.P

theorem roundsOK : Major SignedCase.x (fun a => rounds a.P) :=
  ((((const 3).mul sd).mul sm).add (const 1)).lower fun a => rounds_bound a.P

theorem stepsOK : Major SignedCase.x (fun a => (plan a.P).K) :=
  (((const 32768).mul (sd.pow 3)).mul (sm.pow 3)).lower fun a => (budget_scale a.P).2.le

theorem signedSeed : Major SignedCase.x (fun a => Bits.EndOne.size a.P (digits a.x)) := by
  simp only [Bits.EndOne.size,Tariff.Signed.Tape.seedSize,Bits.Signed.spanBits,Bits.Signed.bump,
    Bits.Signed.pitch]
  exact majorSW sd sm roundsOK stepsOK

theorem capped (level : ℕ) : Major SignedCase.x (fun a => max
    (messageCap (Tariff.Signed.capacity a.P))
    ((Bits.EndOne.band a.P (digits a.x) level).W 32)) := by
  simp only [Bits.EndOne.band]
  exact scaled (x:=SignedCase.x) (b:=fun a => Tariff.Signed.capacity a.P)
    (s:=fun a => Bits.EndOne.size a.P (digits a.x)) signedH signedSeed level

theorem signed (level : ℕ) :
    ∃ k, ∀ (x : Input) [NeZero x.d] (P : One.Input (Fin x.d)), (x.eps:ℝ) = P.ε →
      max (messageCap (Tariff.Signed.capacity P)) ((Bits.EndOne.band P (digits x) level).W 32) ≤
        ceiling x k := by
  obtain ⟨j,ok⟩ := (capped level).cut
  exact ⟨j,fun t _ P e => ok ⟨t,P,e⟩⟩

structure Case (v : ℝ) where
  x : Input
  [pos : NeZero x.d]
  P : Problem (Fin x.d)
  exponent : P.p = v
  eps : (x.eps:ℝ) = P.ε

attribute [instance] Case.pos
variable {v : ℝ}

def overhead (v : ℝ) := ⌈65536 + 1/gain + v + 1/(v-1)⌉₊
def factor (v : ℝ) := ⌈max 1 (1/(v-1))⌉₊

theorem finite_size (a : Case v) :
    (Tariff.Finite.capacity (RatGame.rounded a.P a.x.snap)).H ≤
      ((overhead v + a.x.d + digits a.x)^factor v)^400 := by
  let P := a.P
  have h := (repr_size a.x).2
  rw [a.eps] at h
  have g := log_cost h a.P.hε
  have base : P.base.x ≤ ((overhead v + a.x.d + digits a.x:ℕ):ℝ) := by
    change 65536+1/gain+Fintype.card (Fin a.x.d)+a.P.p+Real.log (1/a.P.ε)+1/(a.P.p-1) ≤ _
    rw [a.exponent,Fintype.card_fin]
    push_cast
    unfold overhead
    linarith [Nat.le_ceil (65536+1/gain+v+1/(v-1))]
  have stretch : P.envelope.x ≤ (((overhead v + a.x.d + digits a.x)^factor v:ℕ):ℝ) := by
    change P.base.x ^ max 1 (1/(a.P.p-1)) ≤ _
    rw [a.exponent,Nat.cast_pow,← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le P.base.one (Nat.le_ceil _)).trans
      (Real.rpow_le_rpow P.base.pos.le base (by positivity))
  change ⌈P.envelope.x ^ 400⌉₊ ≤ _
  rw [Nat.ceil_le,Nat.cast_pow]
  exact pow_le_pow_left₀ P.envelope.pos.le stretch _

set_option exponentiation.threshold 512 in
theorem finite (v : ℝ) (level : ℕ) :
    ∃ k, ∀ (x : Input) [NeZero x.d] (P : Problem (Fin x.d)), P.p = v → (x.eps:ℝ) = P.ε →
      max (messageCap (Tariff.Finite.capacity (RatGame.rounded P x.snap)))
        ((Bits.EndFinite.band P (digits x) level x.snap).W 32) ≤ ceiling x k := by
  let x := @Case.x v
  let P := fun a : Case v => RatGame.rounded a.P a.x.snap
  have h : Major x (fun a => (Tariff.Finite.capacity (P a)).H) :=
    (((((const (overhead v)).add dim).add words).pow (factor v)).pow 400).lower finite_size
  have inc := h.add (const 9)
  have charge := ((const 1).add h).add (h.add (h.mul h))
  have delta := charge.add ((inc.mul h).mul h)
  have seed : Major x (fun a => Bits.EndFinite.size a.P (digits a.x) a.x.snap) :=
    words.add ((delta.mul h).add (inc.mul h))
  obtain ⟨j,ok⟩ := (scaled (b:=fun a => Tariff.Finite.capacity (P a)) h seed level).cut
  exact ⟨j,fun t _ Q p e => ok ⟨t,Q,p,e⟩⟩

end FixedPoint.Online.Proof.ScaleUp
