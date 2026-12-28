import FixedPoint.OpCondition
import FixedPoint.OpDedup

noncomputable section
open Finset
namespace FixedPoint.Tariff.Finite

open RatGame RatGame.View Can
variable {J : Type} [Fintype J] [Nonempty J] {P : Data J} {s : Scale (P.p-1) P.z}
  {b : Size} {R U : Ports}

variable {d : State J} {w : View d} {p q : Profile}
omit [Nonempty J]

def inherited (a : Stored b R p) (sub : p.marks ⊆ q.marks)
    (e : ∀ i, Can b R 34 (q.edge i)) (i : Fin q.n) :
    Can b R 41 (p.f ((q.edge i.val+q.edge (i.val+1))/2)) := by
  let v : Profile := ⟨q.marks,p.f,fun _ _ h => p.flat _ _ (fun z hz => h z (sub hz))⟩
  have flat : ∀ x, q.edge i.val < x → x < q.edge (i.val+1) →
      p.f x = p.f ((q.edge i.val+q.edge (i.val+1))/2) :=
    fun _ l u => (v.constant_on (k:=i.val) i.isLt l u).symm
  have h := q.interval i.isLt
  have price := ((a.area (e (i.val+1))).sub (a.area (e i.val))).div
    ((e (i.val+1)).sub (e i.val))
  rw [p.increment h.1 h.2.2 h.2.1.le flat,mul_div_cancel_right₀ _ (sub_pos.mpr h.2.1).ne'] at price
  exact price

theorem count (p : Profile) : p.keys.card ≤ p.marks.card+2 := by
  have g := p.size
  unfold Profile.n at g
  omega

def write (h : p.marks.card+2 ≤ b.H) (u : ∀ x ∈ p.marks, Can b R 27 x)
    (v : ∀ i : Fin p.n, Can b R 83 (p.weight i.val)) :
    Block b R 89 (fun S => Stored b S p) := by
  have w := (count p).trans h
  have e := Can.ordered w u
  have n : Fintype.card (Fin p.keys.card) ≤ b.H := by simpa using w
  have g : Fintype.card (Fin p.n) ≤ b.H := by simpa using p.last.le.trans w
  have m : Fintype.card ↥p.marks ≤ b.H := by simp;omega
  have t := ((one (b:=b) (R:=R)).save.pair (Block.all m fun i => (u i i.property).save)).pair
    ((Block.all n fun i => (e i.val).save).pair (Block.all g fun i => (v i).save))
  refine (t.up (l:=89) (by decide)).weaken ?_
  rintro S _ ⟨⟨a,r⟩,k,z⟩
  refine ⟨p.last.le.trans w,fun x hx => r ⟨x,hx⟩,?_,fun i hi => z ⟨i,hi⟩⟩
  intro i
  by_cases l : i < p.keys.card
  · exact k ⟨i,l⟩
  · rwa [Profile.edge,dif_neg l]

variable [DecidableEq J] {t : w.Ticket s}

def reward (a : Frame b R s w) (y : Chosen b R t) (j : J) {x : ℝ}
    (u : Can b R 36 x) : Can b R 80 (t.reward j x) := by
  have inc (i) : Can b R 38 (flag (t.inc i j x)) :=
    ((a.point j _).le u).conj (u.le (a.point j _))
  have other : Can b R 38 (flag (t.other j x)) := by
    apply ((a.med j).lt u).choose (l:=0)
    · intro h
      have e : t.other j x ↔ t.label = (j,false) := by
        unfold Ticket.other side
        rw [Prod.ext_iff,eq_comm (a:=j)]
        cases t.label.2 <;> simp [h]
      rw [e];exact read (y.which _)
    · intro h
      have e : t.other j x ↔ t.label = (j,true) := by
        unfold Ticket.other side
        rw [Prod.ext_iff,eq_comm (a:=j)]
        cases t.label.2 <;> simp [h]
      rw [e];exact read (y.which _)
  have weight (i) := read (b:=b) (y.weight i)
  have mean : Can b R 76 t.meanE :=
    avg (μ:=t.μ) y.size weight fun i => offset a (y.coeff i)
  have denom : Can b R 78 t.ν :=
    ((read a.head.margin).div two).add ((numeral 8 (by decide)).mul mean)
  have bar (e) : Can b R 5 (cbar t.μ t.c j e) :=
    avg (μ:=t.μ) y.size weight fun i => (read (y.coeff i j e)).abs
  have cost : Can b R 71 (t.residual j x) := by
    apply total (k:=69) a.fits.edge
    intro e
    exact (bar e).mul ((a.height j e).mul ((((a.ends j e).1.le u).conj (u.le (a.ends j e).2))))
  exact ((existsFlag y.size inc).add other).add (cost.div denom)

def update (a : Frame b R s w) (y : Chosen b R t)
    (rawBound : ∀ j, (w.axis j).marks.card + (3*(s.N+1)+1) ≤ b.H)
    (h : ∀ j, (t.push j).marks.card+2 ≤ b.H) :
    Block b R 92 (fun S => ∀ j, Stored b S (t.push j)) := by
  apply Block.all a.fits.dim
  intro j
  let I := ↥(w.axis j).marks ⊕ Option (s.Edge ⊕ (s.Edge ⊕ s.Edge))
  let raw : I → ℝ := Sum.elim Subtype.val fun k =>
    k.elim (w.m j) (Sum.elim (w.v s j) (Sum.elim (fun e => (w.C s j e).a) (fun e => (w.C s j e).b)))
  have n : Fintype.card I ≤ b.H := by
    simp only [I,Fintype.card_sum,Fintype.card_coe,Fintype.card_option,
      Scale.Edge,Fintype.card_fin]
    have := rawBound j;omega
  have data (i : I) : Can b R 27 (raw i) := by
    rcases i with i|(_|(i|i|i))
    · exact (read ((a.stored j).marks _ i.property)).up (by decide)
    · exact (a.med j).up (by decide)
    · exact (a.point j i).up (by decide)
    · exact (a.ends j i).1
    · exact (a.ends j i).2
  have e : (t.push j).marks = univ.image raw := by
    ext x
    simp [Ticket.push,View.keys,mem_image,raw,I,Sum.exists,Option.exists]
    grind
  have u (x : ℝ) (hx : x ∈ (t.push j).marks) : Can b R 27 x := by
    let i := representative raw x (e ▸ hx)
    exact i.property ▸ data i.val
  have edge := Can.ordered ((count (t.push j)).trans (h j)) u
  refine ((classifiedImage n raw data _ e).pair (write (h j) u ?_)).weaken
    (fun _ _ v => v.2)
  intro i
  have m := ((edge i.val).add (edge (i.val+1))).div two
  have v := inherited (a.stored j) (fun _ h => mem_union_left _ h) edge i
  exact v.mul (one.add ((reward a y j m).div two))

end FixedPoint.Tariff.Finite
