import Machine.FnSendFace

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

def slot (v : Point S) (s : String) (l : Hyp (Fin D)) (d : Fin D) (t : (scale X).Mark) :=
  cube v s (hypNum l) d.val ((scale X).markNumber t)

def faceKeys := ["lower","higher","3/low","3/high"]
def storeCmd := [put₃ "low" (r "u") (r "j") (r "c") (r "lower"),
  put₃ "high" (r "u") (r "j") (r "c") (r "higher")]
structure Slots (X : Data (Fin D)) (w : View b₀) (l : Hyp (Fin D)) (d : Fin D)
    (t : (scale X).Mark) (a v : Point S) : Prop where
  same : Same a v faceKeys
  lower : (num v "lower":ℝ) = loFace (X:=X) (scale X) w l d t
  higher : (num v "higher":ℝ) = hiFace (X:=X) (scale X) w l d t
  lo : slot (X:=X) v "3/low" l d t = num v "lower"
  hi : slot (X:=X) v "3/high" l d t = num v "higher"
  old : ∀ l' d' t', position X l' d' t' ≠ position X l d t →
    ∀ s, s ∉ twoNames → slot (X:=X) v s l' d' t' = slot (X:=X) a s l' d' t'

set_option maxHeartbeats 1800000 in
theorem saveFaces (h : Budget p X B) (g : Measured X (w₀.axis d) (B.W 0))
    (f : AtFace X w₀ l d t a) (width : Narrow X B w₀) :
    ∃ v, Front p (faceCmd++storeCmd) a v ∧ Slots X w₀ l d t a v := by
  obtain ⟨u,run,c⟩ := faceRun h g f
  let i := hypNum l
  let j := d.val
  let k := (scale X).markNumber t
  let y := u.write ⟨"3/low",i,j,k⟩ (num u "lower")
  let v := y.write ⟨"3/high",i,j,k⟩ (num u "higher")
  have ax : ⌊val u.mem (r "u")⌋₊ = i := by rw [reg,c.same.num _ (by decide),f.hyp,Nat.floor_natCast]
  have co : ⌊val u.mem (r "j")⌋₊ = j := by rw [reg,c.same.num _ (by decide),f.axis,Nat.floor_natCast]
  have mk : ⌊val u.mem (r "c")⌋₊ = k := by rw [reg,c.same.num _ (by decide),f.pos,Nat.floor_natCast]
  have frame : Same a u faceKeys := c.same.more (by decide)
  have l₀ := store (h.cap (i:=2) (by decide)) (width.lo l d t) c.low
  have h₀ := store (h.cap (i:=2) (by decide)) (width.hi l d t) c.high
  have writes : Front p storeCmd u v := .cons (.put ax co mk rfl l₀)
    (.cons (.put (a:=y) (e:=r "higher") ax co mk rfl h₀) .nil)
  refine ⟨v,run.append writes,writeCube (writeCube frame (by decide) _ _ _ _) (by decide) _ _ _ _,
    c.low,c.high,?_,?_,?_⟩
  · simp only [slot,v,y,cubeAfter,i,j,k];simp; rfl
  · simp only [slot,v,cubeAfter,i,j,k];simp; rfl
  intro l' d' t' ne s fresh
  have diff : ¬ (hypNum l'=i ∧ d'.val=j ∧ (scale X).markNumber t'=k) := by
    rintro ⟨a',b',c'⟩
    exact ne (by unfold position;rw [a',b',c'])
  have keep : slot (X:=X) u s l' d' t' = slot (X:=X) a s l' d' t' := by
    -- A register write has a different address from a stored face.
    exact c.same.heap s fresh _ _ _
  unfold slot v y
  rw [cubeAfter,if_neg (fun h => diff h.2),cubeAfter,if_neg (fun h => diff h.2)]
  exact keep

end FixedPoint.Online.Proof.Rational
