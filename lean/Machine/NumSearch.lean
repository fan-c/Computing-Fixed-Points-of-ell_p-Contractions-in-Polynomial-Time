import Machine.NumInvert

noncomputable section
namespace FixedPoint.Online.Proof.Slices
open Bits Cells Selection
variable {S : Type} {p : Env S} {a v : Point S} {i j m w : ℕ}
  {c : Curve m} {b x : ℝ}

theorem stop (v : Point S) (flag : num v "found" = 1) (n i : ℕ) :
    ∀ t, Path p (.iter "piece" i n keep visit::t) v t v := by
  intro t
  cases n with
  | zero => exact .internal rfl rfl rfl .refl
  | succ n =>
    have e : val (push v.mem ⟨"piece",0,0,0⟩ i) keep ≠ 1 := by
      change (if num v "found" = 0 then (1:ℚ) else 0) ≠ 1
      simp [flag]
    exact .internal (by simp [Point.cursor,step,dispatch,e]) rfl rfl .refl

theorem search (h : Ready p a j w c b x) (fuel : ℕ) (rem : i+fuel=m)
    (f : Waiting a j c b x i v) (below : i < m) :
    ∃ y, (∀ t, Path p (.iter "piece" i fuel keep visit::t) v t y) ∧ Same a y scratch ∧
      num y "found" = 1 ∧ (num y "inv":ℝ) = x := by
  induction fuel generalizing i v with
  | zero => omega
  | succ n ih =>
    have d : val (push v.mem ⟨"piece",0,0,0⟩ i) keep = 1 := by
      change (if num v "found" = 0 then (1:ℚ) else 0) = 1
      rw [if_pos f.flag]
    obtain ⟨z,load,g⟩ := read h f below
    have tick (y : Point S) (e : Runs p choosePiece z y) (u : Point S)
        (tail : ∀ t, Path p (.iter "piece" (i+1) n keep visit::t) y t u) :
        ∀ t, Path p (.iter "piece" i (n+1) keep visit::t) v t u := by
      have st : Runs p visit (v.set "piece" i) y := (load.append (.cons e .nil)).blockRun
      exact fun t => .internal (b:=v.set "piece" i)
        (by simp [Point.cursor,step,dispatch,d,Point.set,Point.write]) rfl rfl
        ((st _).join (tail t))
    rcases le_or_gt x (c.e (i+1)) with l|l
    · obtain ⟨y,k,s,q,r⟩ := found h g below l
      exact ⟨y,tick y k y (stop y q _ _),s,q,r⟩
    obtain ⟨y,k,s⟩ := miss h g below l
    have more : i+1 < m := by
      by_contra! e
      rw [show i+1=m by omega,c.last] at l
      exact h.inside.2.not_gt l
    obtain ⟨o,path,r⟩ := ih (i:=i+1) (by omega) s more
    exact ⟨o,tick y k o path,r⟩

theorem run {axis prob extra : E} (h : Ready p a j w c b x)
    (axisEq : val a.mem axis = j) (roomJ : j ≤ p.W)
    (bias : (val (a.set "ja" j).mem extra:ℝ) = b)
    (goal : ∀ q : ℚ, (q:ℝ) = b →
      (val ((a.set "ja" j).set "bias" q).mem prob : ℝ) * ((cell a "1/Z" j 0:ℝ)+b) =
        c.cdf b x)
    (fuel : m ≤ p.K) :
    ∃ y, Runs p (invert axis prob extra) a y ∧ Same a y scratch ∧ (num y "inv":ℝ) = x := by
  let z := a.set "ja" j
  let q := val z.mem extra
  let u := z.set "bias" q
  let d := val u.mem prob * (cell a "1/Z" j 0+q)
  let v := ((u.set "need" d).set "inv" 0).set "found" 0
  have cap := h.capacity
  unfold room at cap
  have A : bitsOK p.W q := by
    apply fits (n:=w) _ (by omega)
    rw [show (q:ℝ) = b from bias];exact h.bias
  have de : (d:ℝ) = c.cdf b x := by
    unfold d
    rw [Rat.cast_mul,Rat.cast_add,show (q:ℝ) = b from bias]
    exact goal q bias
  have B : bitsOK p.W d := by
    apply fits (n:=w) _ (by omega)
    rw [de];exact h.target
  have st : Front p (setup axis prob extra) a v := by
    refine .cons (.set axisEq (fit_nat (p:=p) roomJ)) (.cons (.set rfl A)
      (.cons (.set ?_ B) (.cons (.set rfl (fit_zero _)) (.cons (.set rfl (fit_zero _)) .nil))))
    change val u.mem prob * (cell a "1/Z" ⌊(j:ℚ)⌋₊ 0 + q) = d
    rw [Nat.floor_natCast]
  have waiting : Waiting a j c b x 0 v := by
    refine ⟨?_,rfl,bias,?_,rfl,by rw [c.first];exact h.inside.1⟩
    · exact (((((Same.refl a).set (s:="ja") (by decide) _).set (s:="bias") (by decide) _).set
        (s:="need") (by decide) _).set (s:="inv") (by decide) _).set (by decide) _
    · rw [c.first,c.zero,sub_zero];exact de
  have positive : 0 < m := by
    by_contra! e
    have bad := c.last
    rw [congrArg c.e (show m=0 by omega),c.first] at bad
    exact zero_ne_one bad
  obtain ⟨y,path,same,flag,out⟩ := search h m (by simp) waiting positive
  have len : ⌊val v.mem count⌋₊ = m := by
    change ⌊cell a "1/m" ⌊(j:ℚ)⌋₊ 0⌋₊ = _
    rw [Nat.floor_natCast,h.data.len,Nat.floor_natCast]
  have go : Runs p (.loop "piece" count keep visit) v y :=
    fun t => .internal (by simp [Point.cursor,step,dispatch,len,fuel]) rfl rfl (path t)
  have guard : Runs p (.guard (r "found")) y y := .guard flag
  exact ⟨y,(st.append (.cons go (.cons guard .nil))).blockRun,same,out⟩

end FixedPoint.Online.Proof.Slices
