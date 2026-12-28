import Machine.FnAsk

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

variable {k₁ : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N} {d : Fin p.x.d}
  {x₁ : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ}

open Check
variable {ts : List (innerBox p P level z k₁).M}

structure Located (p : Env S) [NeZero p.x.d] (P : Problem (Fin p.x.d)) (level : ℕ)
    (z : Bank (Design.scale (rounded P p.x.snap)) (n+1))
    (ms : List (boxGame p P level z).M) (q : View.Key (scale (rounded P p.x.snap)) → ℝ)
    (k : Fin p.x.d → Fin (scale (rounded P p.x.snap)).N)
    (ts : List (innerBox p P level z k).M)
    (x : Inner.Key (scale (rounded P p.x.snap)).shape → ℝ) (v : Point S) : Prop where
  trials : Trials p P level z ms q k ts v
  count : ts.length < (innerBox p P level z k).N
  index : num v "inner" = ts.length
  site : ∀ d, Value p P level z k x d v

def points (a : Point S) (d : ℕ) := (List.range d).map fun j => cell a "1/point" j 0

theorem Asking.packet (f : Asking p P level z k₁ x₁ a p.x.d v)
    (const : Constants p (rounded P p.x.snap) v) :
    let X := rounded P p.x.snap
    let y := points v p.x.d
    Wire v queryLen (mapMsg X.bits p.x.snap y).data ∧
      y.length = p.x.d ∧ vector p.x.d y = point (scale X) z.view k₁ x₁ ∧
      ∀ j, Short ((boardWidth p P level).W 8) (point (scale X) z.view k₁ x₁ j) := by
  intro X y
  have len : y.length = p.x.d := by simp [y,points]
  have eq (j) (lt : j < p.x.d) : cell v "1/point" j 0 = part y j := by simp [part,y,points,lt]
  let msg := (mapMsg X.bits p.x.snap y).data
  have size : msg.length = p.x.d+1 := by unfold msg mapMsg Check.copy;split <;> simp [len]
  have count : ⌊val v.mem queryLen⌋₊ = msg.length := by
    change ⌊num v "d"+1⌋₊ = _
    rw [const.d,Fintype.card_fin,← Nat.cast_succ,Nat.floor_natCast,size]
  refine ⟨⟨count,packet_eq (m:=v.mem) (x:=msg) rfl ?_⟩,len,?_,fun j => (f.sent j j.isLt).1.narrow⟩
  · intro i hi
    rw [size] at hi
    cases i with
    | zero => exact f.head
    | succ i =>
      have ii : i < p.x.d := Nat.lt_of_succ_lt_succ hi
      have entry := (f.sent ⟨i,ii⟩ ii).2
      change wire v (i+1) = part ((X.bits:ℚ)::Check.copy X.bits p.x.snap y) (i+1)
      rw [entry,eq _ ii]
      have u : i < y.length := by omega
      cases e : p.x.snap <;> simp [Walk.tx,Check.copy,part,List.getElem?_eq_getElem u,X]
      rfl
  funext j
  rw [vector,← eq _ j.isLt]
  exact (f.sent j j.isLt).1.point

set_option maxHeartbeats 1800000 in
theorem buildQuery (size : Games.Fits p P level)
    (h : Budget p (rounded P p.x.snap) (boardWidth p P level))
    (rd : Game.Ready z) (hn : n+1 ≤ (rounded P p.x.snap).rounds)
    (g : Trials p P level z ms q k₁ ts a)
    (reply : Center (innerBox p P level z k₁) a.mem.reply x₁)
    (count : ts.length < (innerBox p P level z k₁).N) :
    let X := rounded P p.x.snap
    ∃ v y, Front p Games.find (a.set "inner" ts.length) v ∧ v.backend = a.backend ∧
      Located p P level z ms q k₁ ts x₁ v ∧ Wire v queryLen (mapMsg X.bits p.x.snap y).data ∧
      y.length = p.x.d ∧ vector p.x.d y = point (scale X) z.view k₁ x₁ ∧
      ∀ j, Short ((boardWidth p P level).W 8) (point (scale X) z.view k₁ x₁ j) := by
  intro X
  let b := a.set "inner" ts.length
  have start : Same a b ["inner"] := (Same.refl _).set (by decide) _
  have c := g.copy start (by decide)
  have room : X.bits ≤ p.W := (Nat.le_of_succ_le (Tariff.Finite.fits X).bits).trans h.digit
  let u := record b 0 X.bits
  have head : Runs p (send 0 (r "B")) b u :=
    .put rfl rfl rfl c.base.const.precision (fit_nat (p:=p) room)
  have init : Asking p P level z k₁ x₁ b 0 u :=
    ⟨(Same.refl _).write (by decide) _ _ _,by simp [u,wire_record,X],by simp⟩
  have cnt := dimension (c.base.const.frame init.same (by decide) (by decide))
  obtain ⟨v,go,f⟩ := iterate (p:=p) (s:="j") (R:=Asking p P level z k₁ x₁ b)
    cnt (axisRoom h) init
    (fun i lt _ f => askOne (d:=⟨i,lt⟩) h rd hn (available size) c.base reply f)
  have trial := c.copy f.same (by decide)
  exact ⟨v,points v p.x.d,.cons head (.cons go .nil),f.same.state,
    ⟨trial,count,f.same.num _ (by decide),fun j => (f.sent j j.isLt).1⟩,
    f.packet trial.base.const⟩

end FixedPoint.Online.Proof.Rational
