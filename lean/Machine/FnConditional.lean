import Machine.FnOuterWork

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

open Games Dialog
variable {ms : List (boxGame p P level z).M}
  {q : View.Key (scale (rounded P p.x.snap)) → ℝ}
  {χ : Interior (scale (rounded P p.x.snap)) → Bool}

open Check Finset
variable {c₀ : (boxGame p P level z).Cert} {l : Hyp (Fin p.x.d)}

section
variable {G : Dialog.Game} {r : List ℚ} {f : G.Cert} {ws : List G.M}
  {H : Type} [Fintype H] [DecidableEq H]

theorem givenRows (g : Final G ws r f) (lab : G.M → H) (l : H) (F : G.M → ℝ) :
    let lbl := fun i : f.μ.Support => lab (f.ms i.val)
    let law := f.μ.onSupport
    (law.marginal lbl).w l * (law.given lbl l).avg (fun i => F (f.ms i.val)) =
      ∑ i : Fin ws.length, (if l=lab (ws.get i) then (part r (1+i.val):ℝ) else 0)*F (ws.get i) := by
  intro lbl law
  let h := fun m => if l=lab m then F m else 0
  have id : (law.marginal lbl).w l * (law.given lbl l).avg (fun i => F (f.ms i.val)) =
      f.μ.avg (fun i => h (f.ms i)) := by
    rw [← f.μ.sum_support,Law.avg,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,law.product]
    simp [Law.part,law,lbl,Law.onSupport,h,ite_mul,mul_ite]
  rw [id,paidRows g h]
  simp [h,ite_mul,mul_ite]

end

def massAt (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d)) (i : Fin ms.length) :=
  if l=(ms.get i).label then (part r (1+i.val):ℝ) else 0

def groupMass (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d)) :=
  ∑ i, massAt ms r l i

def groupAvg (ms : List (boxGame p P level z).M) (r : List ℚ) (l : Hyp (Fin p.x.d))
    (F : (boxGame p P level z).M → ℝ) :=
  ∑ i, massAt ms r l i*F (ms.get i)

def subLaw (c : (boxGame p P level z).Cert) (l : Hyp (Fin p.x.d)) :=
  c.μ.onSupport.given (fun i => (c.ms i.val).label) l

variable {r : List ℚ} (g : Final (boxGame p P level z) ms r c₀)
include g

theorem groupIdentity (l : Hyp (Fin p.x.d)) (F : (boxGame p P level z).M → ℝ) :
    (Pick.labels c₀).w l * (subLaw c₀ l).avg (fun i => F (c₀.ms i.val)) = groupAvg ms r l F :=
  givenRows g (fun m => m.label) l F

theorem probIdentity (l : Hyp (Fin p.x.d)) :
    groupMass ms r l = (Pick.labels c₀).w l := by
  simpa only [Law.const,mul_one,groupAvg,groupMass] using
    (groupIdentity g l (fun _ => 1)).symm

end FixedPoint.Online.Proof.Rational
