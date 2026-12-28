import Machine.FnTraverse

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

def lineKeys := ["3/readout","2/rowNorm","3/unit"]
def lineOut := "j" :: "e" :: rowNames

theorem ReadLine.copy {names : List String} (c : ReadLine X w₀ q d e a)
    (f : Same a v names) (ok : ∀ s ∈ lineKeys, s ∉ names) : ReadLine X w₀ q d e v :=
  ⟨fun l => (congrArg Rat.cast (f.heap _ (ok _ (by decide)) _ _ _)).trans (c.raw l),
    (congrArg Rat.cast (f.cell _ (ok _ (by decide)) _ _)).trans c.norm,
    fun l => (congrArg Rat.cast (f.heap _ (ok _ (by decide)) _ _ _)).trans (c.unit l)⟩

theorem initialCopy {names : List String} (c : InitialLine X w₀ q d e a)
    (f : Same a v names) (ok : ∀ s ∈ "2/chi" :: lineKeys, s ∉ names) : InitialLine X w₀ q d e v :=
  ⟨c.1.copy f (fun s t => ok s (List.mem_cons_of_mem _ t)),(f.cell _ (ok _ (by decide)) _ _).trans c.2⟩

theorem dimension (g : Constants p X a) : ⌊val a.mem (r "d")⌋₊ = D := by
  rw [reg,g.d,Nat.floor_natCast,Fintype.card_fin]

theorem axisRoom (h : Budget p X B) : D ≤ p.K := by
  have c := (Tariff.Finite.fits X).dim.trans h.fuel
  rw [Fintype.card_fin] at c;exact c

set_option maxHeartbeats 1800000 in
theorem tableRun (h : Budget p X B) (width : Rates X B w₀ q) (c : Constants p X a)
    (data : ∀ d e, Feature (X:=X) (scale X) w₀ d e d.val a)
    (tags : ∀ (d : Fin D) (e : (scale X).Edge), cell a "2/tag" d.val e.val = (scale X).markNumber (w₀.tag (scale X) d e))
    (center : ∀ i : Fin (nc X), (Check.part a.mem.reply (1+i.val):ℝ) = q ((orders X).cols i)) :
    ∃ v, Runs p Finite.table a v ∧ Same a v lineOut ∧ ∀ d e, InitialLine X w₀ q d e v := by
  let I (i : ℕ) (v : Point S) := Same a v lineOut ∧
    ∀ d e, flat d e < i → InitialLine X w₀ q d e v
  have init : I 0 a := ⟨.refl _,by simp⟩
  have idx (j : Fin D) v (g : I (j.val*((scale X).N+1)) v) :
      I (j.val*((scale X).N+1)) (v.set "j" j.val) := by
    have f : Same v (v.set "j" j.val) ["j"] := (Same.refl _).set (by decide) _
    exact ⟨g.1.set (by decide) _,fun d e i => initialCopy (g.2 d e i) f (by decide)⟩
  have len (j : Fin D) v (g : I (j.val*((scale X).N+1)) v) :
      ⌊val (v.set "j" j.val).mem (r "N"+1)⌋₊ = (scale X).N+1 := by
    change ⌊num v "N"+1⌋₊ = _
    rw [g.1.num _ (by decide),c.countN,← Nat.cast_succ,Nat.floor_natCast]
  have step (j : Fin D) (i : (scale X).Edge) (v : Point S) (g : I (flat j i) v)
      (axis : num v "j" = j.val) :
      ∃ y, Runs p rowCmd (v.set "e" i.val) y ∧ I (flat j i+1) y ∧ num y "j" = j.val := by
    let u := v.set "e" i.val
    have f : Same v u ["e"] := (Same.refl _).set (by decide) _
    have b : Same a u lineOut := g.1.set (by decide) _
    have t : DotInput p X w₀ q j i u :=
      ⟨c.frame b (by decide) (by decide),fun r => by rw [b.reply];exact center r,
        ⟨fun k => (congrArg Rat.cast (b.heap "3/feature" (by decide) _ _ _)).trans
          ((data j i).entry k)⟩,(b.cell "2/tag" (by decide) _ _).trans (tags _ _),axis,rfl⟩
    obtain ⟨y,run,r'⟩ := computeLine h width t
    refine ⟨y,run,⟨b.trans (r'.same.more (by decide)),?_⟩,(r'.same.num _ (by decide)).trans axis⟩
    intro d e lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with eq|eq
    · have diff : d≠j ∨ e≠i := by by_contra! neg;rw [neg.1,neg.2] at eq;exact lt_irrefl _ eq
      exact r'.hold d e diff (initialCopy (g.2 d e eq) f (by decide))
    obtain ⟨rfl,rfl⟩ := flatUnique eq
    exact r'.here
  obtain ⟨v,run,s,b⟩ := traverse (p:=p) (j:="j") (e:="e") (R:=I) (dimension c) (axisRoom h)
    ((Tariff.Finite.fits X).edges.trans h.fuel) init len step idx
  exact ⟨v,run,s,fun d e => b _ _ (flatLt d e)⟩

end FixedPoint.Online.Proof.Rational
