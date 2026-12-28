import Machine.FnBetween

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

variable {r₀' : List ℚ} {i₀ : View.Coord (scale (rounded P p.x.snap))}

open Slices
variable {d : Fin p.x.d} {e : (scale (rounded P p.x.snap)).Edge}
  {t : z.view.Ticket (scale (rounded P p.x.snap))}

theorem pushSize (hn : n+1 ≤ (rounded P p.x.snap).rounds) (rd : Game.Ready z)
    (t : z.view.Ticket (scale (rounded P p.x.snap))) (level : ℕ) (d : Fin p.x.d) :
    Measured (rounded P p.x.snap) (t.fixed_push d) ((boardWidth p P level).W 0) := by
  cases n with
  | zero => exact (z.fixedAdvance hn (slack _) t).impossible.elim
  | succ n => exact measured (Nat.le_of_succ_le hn) (rd.next hn t) (gameSize (p:=p) P level) d

def processed (z : Bank (scale (rounded P p.x.snap)) (n+1)) (d : Fin p.x.d) (k : ℕ) (x : ℝ) :=
  let s := scale (rounded P p.x.snap)
  x = z.view.m d ∨ ∃ e : s.Edge, e.val < k ∧
    (x = z.view.v s d e ∨ x = (z.view.C s d e).a ∨ x = (z.view.C s d e).b)

theorem pushKeys (t : z.view.Ticket (scale (rounded P p.x.snap))) (d : Fin p.x.d) (x : ℝ) :
    x ∈ (t.fixed_push d).keys ↔ x ∈ (z.axis d).keys ∨
      processed (p:=p) z d ((scale (rounded P p.x.snap)).N+1) x := by
  let s := scale (rounded P p.x.snap)
  have keys : processed (p:=p) z d (s.N+1) x ↔ x ∈ z.view.keys s d := by
    simp only [processed,View.keys,mem_insert,mem_union,mem_image,mem_univ,true_and]
    constructor
    · rintro (h|⟨e,_,h|h|h⟩)
      · exact .inl h
      · exact .inr (.inl ⟨e,h.symm⟩)
      · exact .inr (.inr (.inl ⟨e,h.symm⟩))
      · exact .inr (.inr (.inr ⟨e,h.symm⟩))
    rintro (h|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩)
    · exact .inl h
    · exact .inr ⟨e,e.isLt,.inl h.symm⟩
    · exact .inr ⟨e,e.isLt,.inr (.inl h.symm)⟩
    · exact .inr ⟨e,e.isLt,.inr (.inr h.symm)⟩
  have bounds : processed (p:=p) z d (s.N+1) x → 0 ≤ x ∧ x ≤ 1 := by
    rintro (rfl|⟨e,_,rfl|rfl|rfl⟩)
    · exact (z.view.valid d).median.property.1
    · exact s.inside (z.view.valid d) e
    · exact ⟨(z.view.C s d e).lo,(z.view.C s d e).lt.le.trans (z.view.C s d e).hi⟩
    · exact ⟨(z.view.C s d e).lo.trans (z.view.C s d e).lt.le,(z.view.C s d e).hi⟩
  change x ∈ insert 0 (insert 1 (((z.axis d).marks ∪ z.view.keys s d).filter
    fun x => 0 ≤ x ∧ x ≤ 1)) ↔ _ ∨ processed (p:=p) z d (s.N+1) x
  simp only [Profile.keys,mem_insert,mem_filter,mem_union,← keys]
  tauto

end FixedPoint.Online.Proof.Rational
