import Machine.FnArms

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable {D : ℕ} [NeZero D] {X : Data (Fin D)} {B : Band (Tariff.Finite.capacity X)}
  {b₀ : FixedPoint.State (Fin D)} {w₀ : View b₀} {d : Fin D} {t : (Design.scale X).Mark}
  {l : Hyp (Fin D)}

open Games
variable {q : View.Key (scale X) → ℝ} {e : (scale X).Edge}

open Flip
variable {χ : Interior (scale X) → Bool}

def armArg := Finite.chi (r "j") (r "e"+1)*Finite.unit (r "u") (r "j") (r "e"+1)
def armCmd := times "j" (r "d") (times "e" (r "N"-1) (inc "W" armArg))
def armScratch := ["W","j","e"]
def armSource := ["u","1/gap","2/chi","3/unit","2/rowNorm","3/readout"] ++ keys

structure ArmInput (p : Env S) (X : Data (Fin D)) (w : View b₀) (q : View.Key (scale X) → ℝ)
    (χ : Interior (scale X) → Bool) (l : Hyp (Fin D)) (v : Point S) : Prop where
  const : Constants p X v
  hyp : num v "u" = hypNum l
  signs : ∀ i : Interior (scale X), (cell v "2/chi" i.1.val (i.2.val+1):ℝ) = Flip.sign (χ i)
  values : ∀ d e, ReadLine X w q d e v

theorem ArmInput.copy {names : List String} (g : ArmInput p X w₀ q χ l a) (f : Same a v names)
    (ok : ∀ s ∈ armSource, s ∉ names) : ArmInput p X w₀ q χ l v :=
  ⟨g.const.frame f (fun s e => ok s (List.mem_append_right _ e)) (ok _ (by decide)),
    (f.num _ (ok _ (by decide))).trans g.hyp,
    fun i => (congrArg Rat.cast (f.cell _ (ok _ (by decide)) _ _)).trans (g.signs i),
    fun d e => (g.values d e).copy f (fun s e => ok s ((by decide : ∀ s ∈ lineKeys, s ∈ armSource) _ e))⟩

theorem ArmInput.read (g : ArmInput p X w₀ q χ l a) (i : Fin ((scale X).N-1))
    (j : num a "j" = d.val) (k : num a "e" = i.val) :
    (val a.mem armArg:ℝ) = summand X w₀ q χ l (d,i) := by
  change ((cell a "2/chi" ⌊num a "j"⌋₊ ⌊num a "e"+1⌋₊ *
    cube a "3/unit" ⌊num a "u"⌋₊ ⌊num a "j"⌋₊ ⌊num a "e"+1⌋₊:ℚ):ℝ) = _
  rw [g.hyp,j,k,← Nat.cast_succ,Nat.floor_natCast,Nat.floor_natCast,Nat.floor_natCast,
    Rat.cast_mul]
  exact congrArg₂ (·*·) (g.signs (d,i)) ((g.values d (View.interior _ i).castSucc).unit l)

theorem oneLess (g : Constants p X a) : ⌊val a.mem (r "N"-1)⌋₊ = (scale X).N-1 := by
  change ⌊num a "N"-1⌋₊ = _
  rw [g.countN,← Nat.cast_one (R:=ℚ),← Nat.cast_sub ((scale X).many.le),Nat.floor_natCast]

theorem edgeRoom (h : Budget p X B) : (scale X).N-1 ≤ p.K := by
  have fit := (Tariff.Finite.fits X).edges.trans h.fuel;omega

set_option maxHeartbeats 1500000 in
theorem ArmInput.run (h : Budget p X B) (g : ArmInput p X w₀ q χ l a)
    (size : Rates X B w₀ q) (init : (num a "W":ℝ) = initialW X) :
    ∃ v, Runs p armCmd a v ∧ Same a v armScratch ∧ (num v "W":ℝ) = arm X w₀ q χ l := by
  let y := summand X w₀ q χ l
  let I (i : ℕ) (v : Point S) := Same a v armScratch ∧
    (num v "W":ℝ) = initialW X + partialSum order2 y i
  have base : I 0 a := ⟨.refl _,by rw [partialFirst,add_zero,init]⟩
  have idx (d : Fin D) v (f : I (d.val*((scale X).N-1)) v) :
      I (d.val*((scale X).N-1)) (v.set "j" d.val) := ⟨f.1.set (by decide) _,f.2⟩
  have next (d : Fin D) v (f : I (d.val*((scale X).N-1)) v) :
      ⌊val (v.set "j" d.val).mem (r "N"-1)⌋₊ = (scale X).N-1 :=
    oneLess (g.copy (idx d v f).1 (by decide)).const
  have step (d : Fin D) (i : Fin ((scale X).N-1)) v (f : I (flat d i) v)
      (axis : num v "j" = d.val) :
      ∃ u, Runs p (inc "W" armArg) (v.set "e" i.val) u ∧ I (flat d i+1) u ∧ num u "j" = d.val := by
    let z := v.set "e" i.val
    have b : Same a z armScratch := f.1.set (by decide) _
    have eq := (g.copy b (by decide)).read (d:=d) i axis rfl
    have val' : (val z.mem (r "W"+armArg):ℝ) =
        initialW X + partialSum order2 y (order2 (d,i)+1) := by
      change ((num v "W"+val z.mem armArg:ℚ):ℝ) = _
      rw [Rat.cast_add,eq,f.2,partialNext unique2,add_assoc];rfl
    exact ⟨_,setReal (s:="W") (size.prefix χ l _) (h.cap (by decide)) val',
      ⟨b.set (by decide) _,val'⟩,axis⟩
  obtain ⟨v,run,f,c⟩ := traverse (p:=p) (R:=I) (j:="j") (e:="e")
    (dimension g.const) (axisRoom h) (edgeRoom h) base next step idx
  rw [partialLast (ord:=order2) (fun i => flatLt i.1 i.2) y] at c
  exact ⟨v,run,f,c⟩

end FixedPoint.Online.Proof.Rational
