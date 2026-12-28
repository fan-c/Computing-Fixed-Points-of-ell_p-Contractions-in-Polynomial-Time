import Machine.FnAxisTable

noncomputable section
namespace FixedPoint.Online.Proof.Rational
open Bits Cells Selection RatGame
variable {S : Type} {p : Env S} {a v u : Point S} {m n i j k w : ℕ}
  {b : Tariff.Size} {D : Band b} {x y r₀ : ℝ}

open Design
variable [NeZero p.x.d] {P : Problem (Fin p.x.d)} {level : ℕ}
  {z : Bank (Design.scale (rounded P p.x.snap)) (n+1)}

def baseKeys := keys ++ axisNames ++ ["half","1/gap","1/startOf","1/endOf"]

set_option maxHeartbeats 1600000 in
theorem Axes.frame {names : List String} (g : Axes p P level (n+1) z a)
    (f : Same a v names) (ok : ∀ s ∈ baseKeys, s ∉ names) :
    Axes p P level (n+1) z v := by
  have constants := g.constants.frame f
    (fun _ e => ok _ (List.mem_append_left _ (List.mem_append_left _ e))) (ok _ (by decide))
  have data := fun j => (g.data j).frame f (fun _ e => ok _
    (List.mem_append_left _ (List.mem_append_right _ e)))
  refine ⟨constants,⟨(f.num _ (ok _ (by decide))).trans g.table.half,?_,g.table.bits⟩,data⟩
  intro D t
  unfold Selection.left Selection.right
  rw [f.cell "1/startOf" (ok _ (by decide)),f.cell "1/endOf" (ok _ (by decide))]
  exact g.table.edges D t

def Complete (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level n : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1)) (v : Point S) :=
  Axes p P level (n+1) z v ∧
    ∀ j, Table (rounded P p.x.snap) (z.view.valid j) j.val v

set_option maxHeartbeats 2800000 in
theorem partitions (size : Games.Fits p P level)
    (hp : (p.x.p:ℝ) = P.p) (he : (p.x.eps:ℝ) = P.ε)
    (hn : n+1 ≤ (rounded P p.x.snap).rounds) (rd : Game.Ready z)
    (ax : Axes p P level (n+1) z a) :
    ∃ u, Runs p Finite.partitions
        (a.set "epoch" ((rounded P p.x.snap).rounds-(n+1):ℕ)) u ∧ Complete p P level n z u := by
  let X := rounded P p.x.snap
  let b := a.set "epoch" (X.rounds-(n+1):ℕ)
  have boot : Same a b ["epoch"] := (Same.refl _).set (by decide) _
  have start := ax.frame boot (by decide)
  have h := budgetFrom size hp he
  have count : ⌊val b.mem (r "d")⌋₊ = p.x.d := by
    rw [reg,start.constants.d,Nat.floor_natCast,Fintype.card_fin]
  let I (i : ℕ) (v : Point S) := Axes p P level (n+1) z v ∧
    ∀ j : Fin p.x.d, j.val < i → Table X (z.view.valid j) j.val v
  have init : I 0 b := ⟨start,by simp⟩
  have step (i) (hi : i < p.x.d) (v : Point S) (pre : I i v) :
      ∃ y, Runs p partitionBody (v.set "j" i) y ∧ I (i+1) y := by
    let j : Fin p.x.d := ⟨i,hi⟩
    have frame : Same v (v.set "j" i) ["j"] := (Same.refl _).set (by decide) _
    have s := pre.1.frame frame (by decide)
    have ready : Current p X (z.axis j) j.val (v.set "j" i) :=
      ⟨s.constants,s.data j,rfl,by rw [Fintype.card_fin];exact hi⟩
    have g := measured hn rd (gameSize (p:=p) P level) j
    obtain ⟨y,path,f⟩ := partitionAxis h g (z.view.valid j) ready
    refine ⟨y,path,s.frame f.same (by decide),?_⟩
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l|l
    · refine (pre.2 k l).copy ?_
      intro name e t cond
      rw [f.keep name e k.val t l.ne cond,frame.cell _
        ((by decide : ∀ s ∈ arrays, s ∉ ["j"]) name e)]
    · have eq : k=j := Fin.ext l
      subst k;exact f.table
  have fuel : p.x.d ≤ p.K := by
    have dim := (Tariff.Finite.fits X).dim.trans h.fuel
    rw [Fintype.card_fin] at dim;exact dim
  obtain ⟨u,path,eq,tables⟩ := iterate (p:=p) (s:="j") (R:=I) count fuel init step
  exact ⟨u,path,eq,fun j => tables j j.isLt⟩

end FixedPoint.Online.Proof.Rational
