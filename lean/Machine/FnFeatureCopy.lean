import Machine.FnIndex

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Draft
variable {ζ : ℝ} {s : Shape r₀ ζ} {C : Span}

def cube (a : Point S) (s : String) (i j k : ℕ) := fetch ⟨s,i,j,k⟩ a.mem.heap

theorem cubeAfter (a : Point S) (s t : String) (i j k l m n : ℕ) (q : ℚ) :
    cube (a.write ⟨s,i,j,k⟩ q) t l m n =
      if t=s ∧ l=i ∧ m=j ∧ n=k then q else cube a t l m n := by
  simp [cube,Point.write,push,fetch,beq_key]

theorem writeCube {names : List String} (h : Same a v names) {s : String} (ok : s ∈ names)
    (i j k : ℕ) (q : ℚ) : Same a (v.write ⟨s,i,j,k⟩ q) names := by
  refine ⟨h.state,h.past,h.reply,?_⟩
  intro t e l m n
  have ne : t ≠ s := by rintro rfl;contradiction
  simp [Point.write,push,fetch,beq_key,ne,h.heap t e]

def feat (a : Point S) := cube a "3/feature"
def copyKeys := ["t","3/feature"]
def copyTerm := put₃ "feature" (r "j") (r "e") (r "t") (Finite.phi (r "t"))
def copyFeature := times "t" (r "S") copyTerm

structure Copied (a : Point S) (j i n : ℕ) (v : Point S) : Prop where
  same : Same a v copyKeys
  other : ∀ l k t, l ≠ j ∨ k ≠ i → feat v l k t = feat a l k t
  vals : ∀ k, k < n → feat v j i k = phiVal a k

theorem copyRun (len : num a "S" = n) (small : n ≤ p.K) (axis : num a "j" = j)
    (edge : num a "e" = i) (ok : ∀ k, k < n → bitsOK p.W (phiVal a k)) :
    ∃ v, Runs p copyFeature a v ∧ Copied a j i n v := by
  have count : ⌊val a.mem (r "S")⌋₊ = n := by rw [reg,len,Nat.floor_natCast]
  have init : Copied a j i 0 a := ⟨.refl _,fun _ _ _ _ => rfl,by simp⟩
  apply iterate (p:=p) (R:=Copied a j i) count small init
  intro k lt v c
  let z := v.set "t" k
  have f : Same a z copyKeys := c.same.set (by decide) _
  have ja : ⌊val z.mem (r "j")⌋₊ = j := by rw [reg,f.num _ (by decide),axis,Nat.floor_natCast]
  have e : ⌊val z.mem (r "e")⌋₊ = i := by rw [reg,f.num _ (by decide),edge,Nat.floor_natCast]
  have idx : ⌊val z.mem (r "t")⌋₊ = k := Nat.floor_natCast _
  have w : val z.mem (Finite.phi (r "t")) = phiVal a k := by
    change cell z "1/phi" ⌊val z.mem (r "t")⌋₊ 0 = _
    rw [idx,f.cell _ (by decide)];rfl
  refine ⟨_,Runs.put ja e idx w (ok k lt),writeCube f (by decide) _ _ _ _,?_,?_⟩
  · intro l r t different
    change cube _ _ _ _ _ = _
    rw [cubeAfter,if_neg (by rcases different with h|h <;> simp [h])]
    change feat v l r t = _
    exact c.other _ _ _ different
  intro t h
  change cube _ _ _ _ _ = _
  rw [cubeAfter]
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with l|l
  · rw [if_neg (by simp [l.ne])]
    exact c.vals _ l
  · subst t;rw [if_pos (by simp)]

theorem storePhi {u : s.Site} (pieces : Pieces s C w a) (short : Short n u.t)
    (room : phiWidth n (termWidth (thetaBits w) s.n) ≤ p.W)
    (vals : ∀ k, (phiVal v (keyPos s k):ℝ) = s.φI C u k) :
    ∀ j < dim s, bitsOK p.W (phiVal v j) := by
  refine visitKey s (P:=fun j => bitsOK p.W (phiVal v j)) ?_
  intro key
  apply fits _ room
  rw [vals];exact phiSize pieces u short key

end FixedPoint.Online.Proof.Rational
