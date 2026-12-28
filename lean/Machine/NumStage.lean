import Machine.NumBalance

noncomputable section
namespace FixedPoint.Online.Proof.Walk
open One One.Paper Bits.Signed Tariff.Signed.Tape Cells Selection Bits Finset
variable {S : Type} {p : Env S} [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
  {w : Fin p.x.d → Raw} {a v : Point S} {t level : ℕ}

variable {n : ℕ} {s : Layer (p:=p) P w n}
  {ord : s.c.A ≃ Fin (Fintype.card s.c.A)} {j : Sign (Fin p.x.d)}

def serial (s : Layer (p:=p) P w n) (ord : s.c.A ≃ Fin (Fintype.card s.c.A)) :
    CloudStep.Atoms s ≃ Fin (Fintype.card (CloudStep.Atoms s)) :=
  castOrders (blocks (directions p.x.d) ord)

theorem serialAt (ord : s.c.A ≃ Fin (Fintype.card s.c.A)) (i : CloudStep.Atoms s) :
    (serial (p:=p) s ord i).val =
      (i.1.1.val*2+(face i.1.2).val)*Fintype.card s.c.A+(ord i.2).val := by
  rcases i with ⟨j,k⟩
  unfold serial
  rw [castOrders_val,blocks_val,directionVal]

theorem serialSize (s : Layer (p:=p) P w n) :
    Fintype.card (CloudStep.Atoms s) = p.x.d*2*Fintype.card s.c.A := by
  simp [CloudStep.Atoms,Sign]

structure Foundation (a : Point S) (t : ℕ) (s : Layer (p:=p) P w n)
    (ord : s.c.A ≃ Fin (Fintype.card s.c.A)) (k : ℕ) : Prop where
  head : Header p P t w a
  prior : Prior (p:=p) a s ord
  den : DenTable (p:=p) a s (p.x.d*2)
  time : (num a "remain":ℝ) = 1-(plan P).time (n+1)
  col : num a "col" = k

def baseKeys := ["size","1/mass","2/old","2/den","remain","col"] ++ headKeys

variable {k : ℕ}
theorem Foundation.transfer (h : Foundation (p:=p) a t s ord k)
    (g : ∀ l ∈ baseKeys, ∀ i j, cell v l i j = cell a l i j) :
    Foundation (p:=p) v t s ord k := by
  have e (l : String) (ok : l ∈ baseKeys) : num v l = num a l := g _ ok 0 0
  refine ⟨h.head.carry (fun l hl => g _ (List.mem_append_right _ hl)),
    ⟨(e _ (by decide)).trans h.prior.size,?_,?_⟩,?_,?_,(e _ (by decide)).trans h.col⟩
  · intro i;unfold Cells.mass;rw [g _ (by decide)];exact h.prior.mass i
  · intro i j;unfold Cells.old;rw [g _ (by decide)];exact h.prior.old i j
  · intro i hi;rw [g _ (by decide)];exact h.den _ hi
  · rw [e _ (by decide),h.time]

theorem Foundation.carry {keys : List String} (h : Foundation (p:=p) a t s ord k)
    (f : Same a v keys) (ok : ∀ l ∈ baseKeys, l ∉ keys) :
    Foundation (p:=p) v t s ord k :=
  h.transfer (fun l hl => f.cell l (ok _ hl))

structure Column (a : Point S) (s : Layer (p:=p) P w n) (i : CloudStep.Atoms s)
    (k : ℕ) : Prop where
  row : RowAt (p:=p) a s i k
  cost : (Cells.price a k:ℝ) = (plan P).prices s.c i
  fits : bitsOK p.W (Cells.price a k)
  bal : ∀ j : Fin p.x.d, (Cells.balance a k j.val:ℝ) = CloudStep.matrix s i j ∧
    bitsOK p.W (Cells.balance a k j.val)

theorem Column.transfer {i : CloudStep.Atoms s} (h : Column (p:=p) a s i k)
    (z : ∀ j, cand v k j = cand a k j) (c : Cells.price v k = Cells.price a k)
    (b : ∀ j, Cells.balance v k j = Cells.balance a k j) :
    Column (p:=p) v s i k := by
  refine ⟨fun j => by rw [z];exact h.row j,c.symm ▸ h.cost,c.symm ▸ h.fits,?_⟩
  intro j
  rw [b]
  exact h.bal j

structure Stage (a : Point S) (t : ℕ) (s : Layer (p:=p) P w n)
    (ord : s.c.A ≃ Fin (Fintype.card s.c.A)) (k : ℕ) : Prop where
  base : Foundation (p:=p) a t s ord k
  done : ∀ i, (serial (p:=p) s ord i).val < k →
    Column (p:=p) a s i (serial (p:=p) s ord i).val

def stageKeys := ["2/candidate","1/cost","2/balance"] ++ baseKeys

theorem Stage.transfer (h : Stage (p:=p) a t s ord k)
    (g : ∀ l ∈ stageKeys, ∀ i j, cell v l i j = cell a l i j) :
    Stage (p:=p) v t s ord k := by
  refine ⟨h.base.transfer (fun l hl => g _ (List.mem_append_right _ hl)),fun i hi =>
    (h.done i hi).transfer (g "2/candidate" (by decide) _) (g "1/cost" (by decide) _ _)
      (g "2/balance" (by decide) _)⟩

theorem Stage.carry {keys : List String} (h : Stage (p:=p) a t s ord k)
    (f : Same a v keys) (ok : ∀ l ∈ stageKeys, l ∉ keys) :
    Stage (p:=p) v t s ord k :=
  h.transfer (fun l hl => f.cell l (ok _ hl))

def current (p : Env S) [NeZero p.x.d] {P : One.Input (Fin p.x.d)}
    {w : Fin p.x.d → Raw} {n : ℕ} (t : ℕ) (s : Layer (p:=p) P w n)
    (ord : s.c.A ≃ Fin (Fintype.card s.c.A)) (k : ℕ) (l : Heap) :=
  ∀ v : Point S, v.mem.heap = l → Stage (p:=p) v t s ord k

theorem Stage.store (h : Stage (p:=p) a t s ord k) : current p t s ord k a.mem.heap := by
  intro v same
  exact h.transfer fun _ _ _ _ => by unfold cell;rw [same]

theorem startRows (size : Fits (p:=p) P level) (eps : (p.x.eps:ℝ) = P.ε)
    (stock : Stock P w t) (hn : n < (plan P).K)
    (head : Header p P t w a) (prior : Prior (p:=p) a s ord)
    (rem : (num a "remain":ℝ) = 1-(plan P).time n) :
    ∃ b y, Runs p Signed.denom (a.set "stage" n) b ∧
      Front p startMove b y ∧ current p t s ord 0 y.mem.heap := by
  have init : Same a (a.set "stage" n) ["stage"] := (Same.refl _).set (by decide) _
  obtain ⟨b,run,fr,den⟩ := denominators size eps stock hn (head.frame init (by decide))
    (prior.frame init (by decide))
  have f : Same a b ("stage"::denKeys) := (init.more (by decide)).trans (fr.more (by decide))
  let q := num b "remain"*num b "factor"
  let y := (b.set "remain" q).set "col" 0
  have next : (q:ℝ) = 1-(plan P).time (n+1) := by
    unfold q
    rw [Rat.cast_mul,f.num _ (by decide),f.num "factor" (by decide),rem,head.factor,
      Plan.time,Plan.time,sub_sub_cancel,sub_sub_cancel,pow_succ]
  have fit : bitsOK p.W q := by
    apply fits _ (size.high (by decide : 2 ≤ 32))
    rw [next];exact remainWidth level eps hn
  have firstRun : Front p startMove b y := .cons (.set rfl fit) (.cons (.set rfl (fit_zero _)) .nil)
  have z : Same b y ["remain","col"] :=
    ((Same.refl _).set (s:="remain") (by decide) _).set (by decide) _
  have first : Stage (p:=p) y t s ord 0 :=
    ⟨⟨(head.frame f (by decide)).frame z (by decide),
       (prior.frame f (by decide)).frame z (by decide),den.frame z (by decide),next,rfl⟩,
      fun _ h => by omega⟩
  exact ⟨b,y,run,firstRun,first.store⟩

end FixedPoint.Online.Proof.Walk
