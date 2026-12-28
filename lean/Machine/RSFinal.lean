import Machine.RSFields

noncomputable section
namespace FixedPoint.ServiceBridge
open Finset
open Online Online.Check Online.Proof Online.Proof.Dialog PolyOracle.Provider
variable {G : Game} {P : Window G.n} {ms : List G.M} {rows : List (Row G.n)}

variable {n N : ℕ} {w : Fin n → ℚ}

def padded (w : Fin n → ℚ) (i : Fin N) : ℝ :=
  if hi : i.val < n then (w ⟨i.val,hi⟩:ℝ) else 0

theorem padded_in (w : Fin n → ℚ) (b : n ≤ N) (i : Fin n) :
    padded w (i.castLE b) = (w i:ℝ) := by simp [padded,i.isLt]

theorem padded_out (w : Fin n → ℚ) (b : n ≤ N) (i : Fin N) (h : i ∉ Set.range (Fin.castLE b)) :
    padded w i = 0 := by
  rw [padded]
  split
  next k => exact (h ⟨⟨i.val,k⟩,rfl⟩).elim
  rfl

def paddedLaw (b : n ≤ N) (w : Fin n → ℚ)
    (p : ∀ i, 0 ≤ (w i:ℝ)) (t : ∑ i, (w i:ℝ) = 1) : Law (Fin N) where
  w := padded w
  pos i := by rw [padded];split <;> first | exact p _ | exact le_rfl
  total := (Fintype.sum_of_injective (Fin.castLE b) (Fin.castLE_injective _) _
    (padded w) (padded_out w b) (fun i => (padded_in w b i).symm)).symm.trans t

theorem sparse (b : n ≤ N) (p : ∀ i, 0 ≤ (w i:ℝ)) (t : ∑ i, (w i:ℝ) = 1) :
    Fintype.card (paddedLaw b w p t).Support ≤ Fintype.card {i // 0 < (w i:ℝ)} := by
  have low (i : (paddedLaw b w p t).Support) : i.val.val < n := by
    have a : 0 < padded w i.val := i.property
    by_contra e; simp [padded,e] at a
  have pos (i : (paddedLaw b w p t).Support) : 0 < (w ⟨i.val.val,low i⟩:ℝ) := by
    have a : 0 < padded w i.val := i.property
    rwa [padded,dif_pos (low i)] at a
  let f := fun i : (paddedLaw b w p t).Support =>
    (⟨⟨i.val.val,low i⟩,pos i⟩ : {i // 0 < (w i:ℝ)})
  exact Fintype.card_le_of_injective f
    (fun _ _ e => Subtype.ext (Fin.ext (congrArg (fun i => i.val.val) e)))

theorem deliver (h : Header G P) (z : Paired G rows ms) {w : Fin rows.length → ℚ}
    (a : PolyOracle.Provider.Recovered P rows w) : ∃ y, Final G ms (pack 1 w) y := by
  have len := z.length_eq
  have num := a.length.trans_eq h.cap
  have ok : ms.length ≤ G.N := len.symm ▸ num
  have nonempty : 0 < ms.length := len ▸ a.nonempty
  let move := fun i : Fin G.N => if hi : i.val < ms.length then ms.get ⟨i.val,hi⟩
    else ms.get ⟨0,nonempty⟩
  let μ := paddedLaw num w a.nonneg a.total
  have few : Fintype.card μ.Support ≤ G.n + 2 :=
    (sparse num a.nonneg a.total).trans (a.sparse.trans (Nat.le_succ _))
  have hit (i : Fin rows.length) : Aligned G (rows.get i) (move (i.castLE num)) := by
    have k : i.val < ms.length := i.isLt.trans_eq len
    simp [move,k]
    exact (List.forall₂_iff_get.mp z).2 i.val i.isLt k
  have pay (x : G.I → ℝ) (b : G.B.inside x) :
      μ.avg (fun i => G.U.u (move i) x) ≤ 2*G.fee := by
    have g : P.box.inside (x ∘ G.order) := fun j => by
      simp only [PolyOracle.Provider.Window.box,h.low,h.high,Function.comp_apply];exact b _
    rw [Law.avg,← h.fee]
    refine le_trans (le_of_eq (Eq.symm ?_)) (a.bound _ g)
    apply Fintype.sum_of_injective (Fin.castLE num) (Fin.castLE_injective _)
    · intro i k
      change padded w i * _ = _
      rw [padded_out w num i k,zero_mul]
    intro i
    change _ = padded w (i.castLE num) * _
    rw [padded_in,(hit i).pay]
  refine ⟨⟨move,μ,few,pay⟩,ok,by simp [pack,len],rfl,fun i => ?_,fun i => ?_,fun i e => ?_,
    fun i => ?_⟩
  · have k : i.val < rows.length := i.isLt.trans_eq len.symm
    exact (congrArg Rat.cast (packed 1 w ⟨i.val,k⟩)).trans
      (padded_in w num ⟨i.val,k⟩).symm
  · change move (i.castLE ok) = _
    simp [move,i.isLt]
  · change padded w i = _
    rw [padded,dif_neg (not_lt.mpr (len.le.trans e))]
  change Bits.Short _ (padded w i)
  rw [padded]
  split
  next k =>
    have words : ∀ r ∈ rows, ∀ j, PolyOracle.Bits.Short (G.D.W G.side.row) (r.g j) := by
      intro r hr
      obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hr
      exact (hit l).small.2
    exact Bits.Short.up (a.short G.b.ample (G.D.base _) G.dim
      (num.trans G.steps) words ⟨i.val,k⟩) (next_width G.D _)
  exact Bits.zero.up (Nat.zero_le _)

end FixedPoint.ServiceBridge
