import Machine.SimRules

namespace FixedPoint.Online.Proof
open Check One.Paper
variable {S : Type} {p : Env S} {a : Point S} {W n d : ℕ} {x : List ℚ}

theorem log_guard (h : n ≤ 2^W) : n.log2 ≤ W := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← Nat.lt_succ_iff,Nat.log2_lt hn,pow_succ]
  have : 0 < (2:ℕ)^W := by positivity
  omega

theorem fits {q : ℚ} (h : Bits.Short n q) (u : n ≤ W) : bitsOK W q := by
  have z := TM.fitsWord h
  exact decide_eq_true ⟨(log_guard z.1).trans u,(log_guard z.2).trans u⟩

theorem inside_of (l : x.length = d) (h : InCube (vector d x)) : inside d x := by
  refine decide_eq_true ⟨l,fun j => ?_⟩
  have v := h j
  rw [Set.mem_Icc,vector] at v
  exact_mod_cast v

theorem tie_down (z : ℚ) :
    (⌈z-1/2⌉₊:ℚ) = if (⌊z⌋₊:ℚ)+1/2 < z then (⌊z⌋₊:ℚ)+1 else (⌊z⌋₊:ℚ) := by
  have top := Nat.lt_floor_add_one z
  have bot := Nat.le_ceil (z-1/2)
  split
  · rename_i h
    have u : ⌈z-1/2⌉₊ ≤ ⌊z⌋₊+1 := Nat.ceil_le.mpr (by push_cast;linarith)
    have l : ⌊z⌋₊ < ⌈z-1/2⌉₊ := by exact_mod_cast (show (⌊z⌋₊:ℚ) < ⌈z-1/2⌉₊ by linarith)
    rw [show ⌈z-1/2⌉₊ = ⌊z⌋₊+1 by omega];push_cast;rfl
  · rename_i h
    have u : ⌈z-1/2⌉₊ ≤ ⌊z⌋₊ := Nat.ceil_le.mpr (by linarith)
    have l : ⌊z⌋₊ ≤ ⌈z-1/2⌉₊ := by
      by_cases h0 : z < 0
      · rw [Nat.floor_of_nonpos h0.le];simp
      have v : (⌊z⌋₊:ℚ) < ⌈z-1/2⌉₊+1 := by linarith [Nat.floor_le (le_of_not_gt h0)]
      have v' : ⌊z⌋₊ < ⌈z-1/2⌉₊+1 := by exact_mod_cast v
      omega
    rw [le_antisymm u l]

theorem snap_exact {m : Mem} {e : E} (h : val m (r "grid") = 2^n) :
    val m (snapAt e) = nearest n (val m e) := by
  change max (0:ℚ) (⌈val m e * val m (r "grid")-1/2⌉₊:ℚ) / val m (r "grid") = _
  rw [h,max_eq_right (Nat.cast_nonneg _),mul_comm,tie_down]
  rfl

/-- Map replies have exactly the requested number of coordinates.
No size assumption on a returned rational word. -/
structure MapLaw (F : (Fin d → ℝ) → Fin d → ℝ) (o : Service S) : Prop where
  trueMap : Honest d F o
  length : ∀ b (B : ℕ) l, l.length = d → InCube (vector d l) →
    (o b ⟨.map,(B:ℚ)::l⟩).1.length = d

def mapMsg (B : ℕ) (c : Bool) (xs : List ℚ) : Request :=
  ⟨.map,(B:ℚ)::copy B c xs⟩

theorem map_step {F : (Fin d → ℝ) → Fin d → ℝ} {e : E} {c : Bool}
    (law : MapLaw F p.o) (cube : ∀ z, InCube z → InCube (F z))
    (l : x.length = d) (pos : InCube (vector d x))
    (small : d+1 ≤ p.K) (bits : n ≤ p.W) (count : ⌊val a.mem e⌋₊ = d+1)
    (msg : data a.mem (d+1) = (mapMsg n c x).data) :
    let q := mapMsg n c x
    let v := a.atCall p q
    Runs p (.call .map e) a v ∧ (q,v.mem.reply) ∈ v.past ∧
    matchesAt n d c x (q,v.mem.reply) ∧
    vector d v.mem.reply = snap n (F (if c then snap n (vector d x) else vector d x)) ∧
    ∀ i : Fin d, Bits.Short n (vector d v.mem.reply i) := by
  let q := mapMsg n c x
  let ys := (p.o a.backend q).1
  have ln : (copy n c x).length = d := by cases c <;> simp [copy,l]
  have sq : InCube (vector d (copy n c x)) := by
    rw [copy_eq n c l];split
    · exact snap_cube pos n
    · exact pos
  have len : ys.length = d := law.length a.backend n _ ln sq
  have resp : vector d ys = snap n (F (vector d (copy n c x))) :=
    law.trueMap a.backend q n _ rfl ln sq
  have word (i : Fin d) : Bits.Short n (vector d ys i) := by
    rw [resp]
    have g := Grid.spec n (cube _ sq i)
    exact Bits.dyadic g.1 g.2.2
  have fit : ∀ v ∈ ys, bitsOK p.W v := by
    intro v h
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
    have f := word ⟨i,len ▸ hi⟩
    simp only [vector,part,List.getElem?_eq_getElem hi,Option.getD_some] at f
    exact fits f bits
  have ql : q.data.length = d+1 := by simp [q,mapMsg,ln]
  refine ⟨Runs.call (l:=q.data) (count.trans ql.symm) (ql.le.trans small)
    (by rw [ql];exact msg) (len.le.trans (by omega)) fit,List.mem_cons_self,?_,?_,word⟩
  · exact decide_eq_true ⟨rfl,len⟩
  · rw [copy_eq n c l] at resp
    exact resp

end FixedPoint.Online.Proof
