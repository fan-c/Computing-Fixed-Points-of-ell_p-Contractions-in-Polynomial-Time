import Machine.BitResults

/-! Fixed length, little-endian unsigned fields. A signed numerator
and a positive denominator use two fields and a sign bit. Addresses
are bit offsets from the left end marker. -/
namespace FixedPoint.TM
open Bits Tariff

abbrev Tape := List Bool

def field : ℕ → ℕ → Tape
  | 0, _ => []
  | k+1, n => decide (n%2 = 1) :: field k (n/2)

def fetch : ℕ → Tape → Option (ℕ × Tape)
  | 0, s => some (0,s)
  | _+1, [] => none
  | k+1, b::s => (fetch k s).map fun (n,t) => (2*n + if b then 1 else 0,t)

@[simp] theorem field_len (k n : ℕ) : (field k n).length = k := by
  induction k generalizing n <;> simp [field, *]

theorem fetch_field {k n : ℕ} (h : n < 2^k) (s : Tape) :
    fetch k (field k n ++ s) = some (n,s) := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at h; simp [field,fetch,show n = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [field,List.cons_append,fetch,ih (show n/2 < 2^k by omega),Option.map_some,
      decide_eq_true_eq,Option.some.injEq,Prod.mk.injEq,and_true]
    split <;> omega

def widthOK (w : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2^w ∧ q.den ≤ 2^w
instance (w : ℕ) (q : ℚ) : Decidable (widthOK w q) := by unfold widthOK;infer_instance

theorem fitsWord {w : ℕ} {q : ℚ} (h : Short w q) : widthOK w q := by
  obtain ⟨z,e,a,b,_⟩ := encode h
  rw [Rat.cast_inj.mp e] at a b
  exact ⟨a,b⟩

def span (w : ℕ) := 2*w+3
def pack (w : ℕ) (q : ℚ) :=
  decide (q.num < 0) :: (field (w+1) q.num.natAbs ++ field (w+1) q.den)

@[simp] theorem pack_len (w : ℕ) (q : ℚ) : (pack w q).length = span w := by
  simp [pack,span];omega

def parse (w : ℕ) : Tape → Option (ℚ × Tape)
  | [] => none
  | neg::s => do
    let (n,t) ← fetch (w+1) s
    let (d,u) ← fetch (w+1) t
    return (Rat.divInt (if neg then -(n:ℤ) else n) d,u)

theorem parse_pack {w : ℕ} {q : ℚ} (h : widthOK w q) (s : Tape) :
    parse w (pack w q ++ s) = some (q,s) := by
  have a := Nat.two_pow_pos w
  obtain ⟨u,v⟩ := h
  have e : (if q.num < 0 then -(q.num.natAbs:ℤ) else q.num.natAbs) = q.num := by
    split <;> omega
  simp only [pack,parse,List.append_assoc,List.cons_append,fetch_field (show q.num.natAbs < 2^(w+1) by rw [pow_succ];omega),
    fetch_field (show q.den < 2^(w+1) by rw [pow_succ];omega),Option.bind_eq_bind,Option.bind_some,
    decide_eq_true_eq,e,Rat.num_divInt_den]
  rfl

/-- Each scan consumes one mark and one tape bit. No random access. -/
def scan : ℕ → Tape → Option Tape
  | 0,t => some t
  | _+1, [] => none
  | i+1, _::t => scan i t

theorem scan_append (s t : Tape) : scan s.length (s++t) = some t := by
  induction s <;> simp [scan, *]

def read (w i : ℕ) (s : Tape) := do
  let t ← scan i s
  let (q,_) ← parse w t
  return q

structure Ref (w : ℕ) (s : Tape) (x : ℝ) where
  offset : ℕ
  present : ∃ (q : ℚ) (l r : Tape), (q:ℝ) = x ∧ widthOK w q ∧
    l.length = offset ∧ s = l ++ pack w q ++ r

variable {w : ℕ} {s t : Tape} {x : ℝ}

theorem Ref.valid (a : Ref w s x) :
    (∃ q : ℚ, read w a.offset s = some q ∧ (q:ℝ) = x) ∧ a.offset + span w ≤ s.length := by
  obtain ⟨q,l,r,e,h,v,g⟩ := a.present
  rw [← v,g,List.append_assoc]
  refine ⟨⟨q,?_,e⟩,?_⟩
  · simp [read,scan_append,parse_pack h]
  · simp only [List.length_append,pack_len];omega

def Ref.keep (t : Tape) : Ref w s ⊑ₚ Ref w (s++t) := by
  intro x a
  refine ⟨a.offset,?_⟩
  obtain ⟨q,l,r,e,h,v,g⟩ := a.present
  exact ⟨q,l,r++t,e,h,v,by rw [g,List.append_assoc]⟩

def Ref.shift (s : Tape) : Ref w t ⊑ₚ Ref w (s++t) := by
  intro x a
  refine ⟨s.length+a.offset,?_⟩
  obtain ⟨q,l,r,e,h,v,g⟩ := a.present
  exact ⟨q,s++l,r,e,h,by simp [v],by simp [g]⟩

def Ref.here (q : ℚ) (e : (q:ℝ) = x) (h : widthOK w q) : Ref w (pack w q) x :=
  ⟨0,q,[],[],e,h,rfl,by simp⟩

end FixedPoint.TM
