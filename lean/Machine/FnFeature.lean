import Machine.FnFeatureInput

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

def featureCmd := block (featureSite ++ [Finite.interpolate (r "first") (r "index"-r "first"),
  copyFeature])
def featureKeys := siteKeys ++ shared ++ copyKeys

structure Feature {J : Type} [Fintype J] [Nonempty J] {X : Data J} {b : FixedPoint.State J}
    (s : Scale (X.p-1) X.z) (w : View b) (d : J) (e : s.Edge) (j : ℕ) (v : Point S) : Prop where
  entry : ∀ k, (feat v j e.val (keyPos s.shape k):ℝ) = w.φ s d e k

variable {d : Fin p.x.d} {e : (Design.scale (rounded P p.x.snap)).Edge}

set_option maxHeartbeats 2600000 in
theorem featureRun (size : Games.Fits p P level)
    (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (g : Measured (rounded P p.x.snap) (z.axis d) ((boardWidth p P level).W 0))
    (data : Complete p P level n z a) (axis : num a "j" = d.val) (loc : num a "e" = e.val) :
    let s := Design.scale (rounded P p.x.snap)
    ∃ v, Runs p featureCmd a v ∧ Same a v featureKeys ∧
      (∀ l i k, l ≠ d.val ∨ i ≠ e.val → feat v l i k = feat a l i k) ∧
      Feature (X:=rounded P p.x.snap) s z.view d e d.val v := by
  intro s
  let X := rounded P p.x.snap
  let B := boardWidth p P level
  let C := z.view.C s d e
  let x := z.view.v s d e
  have ex : C.mem x := (s.label (z.view.valid d) x (s.inside (z.view.valid d) e)).property
  let t := directSite s.shape C x ex
  obtain ⟨u,pre,f,pieces,first,index',width⟩ := featureLocation (d:=d) (e:=e) h g data axis loc
  have c := (data.copy f (by decide)).1.constants
  have len : num u "S" = dim s.shape := by rw [dimEq];exact c.basis
  let q := num u "index"-num u "first"
  have arg : (q:ℝ) = t.t := by
    unfold q;rw [Rat.cast_sub,index',first,Rat.cast_natCast];rfl
  have short : Short (B.W 31) t.t := width.up (B.mono (by decide))
  obtain ⟨v,run,k,_,_,values⟩ := Selection.interpolate size C t u
    (r "first") (r "index"-r "first") q pieces c.degree len first rfl arg short
  have fit := Tariff.Finite.fits X
  have room : B.W 32 ≤ p.W := h.room
  have ok := storePhi (p:=p) (u:=t) pieces short
    ((phiReserve B fit.degree).trans room) values
  have count : dim s.shape ≤ p.K := by rw [dimEq];exact fit.basis.trans h.fuel
  have before : Same a v (siteKeys ++ shared) :=
    (f.more (by decide)).trans (k.more (by decide))
  obtain ⟨y,path,save⟩ := copyRun (p:=p) ((k.num "S" (by decide)).trans len) count
    ((before.num _ (by decide)).trans axis) ((before.num _ (by decide)).trans loc) ok
  refine ⟨y,(pre.append (.cons run (.cons path .nil))).blockRun,
    (before.more (by decide)).trans (save.same.more (by decide)),?_,⟨?_⟩⟩
  · intro l i k ne
    rw [save.other _ _ _ ne]
    exact before.heap "3/feature" (by decide) _ _ _
  intro k
  rw [save.vals _ (key_bound k),values]
  exact congrFun (directFeatures s.shape ex) k

end FixedPoint.Online.Proof.Rational
