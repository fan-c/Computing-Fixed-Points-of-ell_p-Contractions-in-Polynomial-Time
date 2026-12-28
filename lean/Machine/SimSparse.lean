import Machine.SimRows

noncomputable section
namespace FixedPoint.Online.Proof.Cells
open Check
variable {S : Type} {p : Env S} {a b : Point S} {I : Type} [Fintype I] {d n i : ℕ}
  {μ : Law I} {f : I → Fin d → ℝ} {h : ℝ}
  {order : Fin (Fintype.card I) ≃ I}

structure Entries (a : Point S) (h : ℝ) (μ : Law I) (f : I → Fin d → ℝ) (l : List I) : Prop where
  nodup : l.Nodup
  size : num a "size" = l.length
  atRow : ∀ i k, l[i]? = some k → (mass a i:ℝ) = μ.w k ∧
    ∀ j : Fin d, (old a i j:ℝ) * h = f k j

def Holds (a : Point S) (h : ℝ) (μ : Law I) (f : I → Fin d → ℝ) :=
  ∃ l, Entries a h μ f l ∧ ∀ k, k ∈ l

theorem Holds.count (e : Holds a h μ f) : num a "size" = Fintype.card I := by
  obtain ⟨l,z,all⟩ := e
  have bij : Function.Bijective l.get :=
    ⟨fun _ _ h => z.nodup.get_inj_iff.mp h, fun k => List.mem_iff_get.mp (all k)⟩
  have eq := Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [Fintype.card_fin] at eq
  exact z.size.trans (congrArg _ eq)

theorem Entries.add {l : List I} (e : Entries a h μ f l) {k : I} (fresh : k ∉ l)
    (size : num b "size" = ↑(l.length+1:ℕ)) (m : (mass b l.length:ℝ) = μ.w k)
    (z : ∀ j : Fin d, (old b l.length j:ℝ) * h = f k j)
    (stable : ∀ i, i < l.length → mass b i = mass a i ∧ ∀ j, old b i j = old a i j) :
    Entries b h μ f (l++[k]) := by
  refine ⟨List.nodup_append.mpr ⟨e.nodup,by simp,?_⟩,by simpa using size,?_⟩
  · intro i hi j hj
    obtain rfl := List.mem_singleton.mp hj
    exact fun eq => fresh (eq ▸ hi)
  intro i x hx
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi] at hx
    obtain ⟨u,v⟩ := stable i hi
    rw [u];simp_rw [v]
    exact e.atRow _ _ hx
  obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp hx
  simp only [List.length_append,List.length_singleton] at hl
  obtain rfl : i = l.length := by omega
  rw [List.getElem?_append_right le_rfl,Nat.sub_self] at hx
  simp only [List.getElem?_cons_zero,Option.some.injEq] at hx
  rw [← hx]
  exact ⟨m,z⟩

structure Buffer (p : Env S) (a : Point S) (h : ℝ) (order : Fin (Fintype.card I) ≃ I)
    (μ : Law I) (f : I → Fin d → ℝ) : Prop where
  dim : num a "d" = d
  cols : num a "col" = Fintype.card I
  amount : Fintype.card I ≤ p.K
  index : Fintype.card I ≤ p.W
  cap : d ≤ p.K
  weight : ∀ i, (load a i.val:ℝ) = μ.w (order i)
  word : ∀ i : Fin (Fintype.card I), bitsOK p.W (load a i.val)
  position : ∀ i j, (cand a i.val j.val:ℝ)*h = f (order i) j
  fit : ∀ i : Fin (Fintype.card I), ∀ j, j < d → bitsOK p.W (cand a i.val j)

def Seen (a : Point S) (h : ℝ) (order : Fin (Fintype.card I) ≃ I)
    (μ : Law I) (f : I → Fin d → ℝ) (i : ℕ) (b : Point S) :=
  FrameEq a.mem.heap b.mem.heap ∧ b.mem.reply = a.mem.reply ∧
    num b "remain" = num a "remain" ∧
    ∃ l, Entries b h μ.onSupport (fun k => f k.val) l ∧
      ∀ k, k ∈ l ↔ (order.symm k.val).val < i

theorem rejected {i : ℕ} (w : ¬ 0 < load b i) :
    Runs p compactBody (b.set "a" i) (b.set "a" i) := by
  have t : val (b.set "a" i).mem (lt 0 (ans (r "a"))) ≠ 1 := by
    change (if (0:ℚ) < load b ⌊(i:ℚ)⌋₊ then (1:ℚ) else 0) ≠ 1
    simp [Nat.floor_natCast,w]
  exact fun f => .internal (by simp [compactBody,onlyIf,Point.cursor,step,dispatch,t])
    rfl rfl (Runs.skip f)

theorem step (B : Buffer p a h order μ f) (hi : i < Fintype.card I)
    (c : Seen a h order μ f i b) :
    ∃ v, Runs p compactBody (b.set "a" i) v ∧ Seen a h order μ f (i+1) v := by
  obtain ⟨same,reply,remain,l,e,all⟩ := c
  let u : Fin (Fintype.card I) := ⟨i,hi⟩
  have loaded : load b i = load a i := congrArg (fun ys => part ys i) reply
  have w : (load b i:ℝ) = μ.w (order u) := by rw [loaded];exact B.weight u
  have id (k : μ.Support) : (order.symm k.val).val = i ↔ k.val = order u := by
    change (order.symm k.val).val = u.val ↔ _
    rw [← Fin.ext_iff,Equiv.symm_apply_eq]
  by_cases ok : 0 < load b i
  · let k : μ.Support := ⟨order u,by rw [← w];exact_mod_cast ok⟩
    have fresh : k ∉ l := by rw [all,(id k).mpr rfl];simp
    have len : l.length+1 ≤ p.W := by
      have nd : (l++[k]).Nodup :=
        List.nodup_append.mpr ⟨e.nodup,by simp,by simpa using
          (show ∀ j ∈ l, j ≠ k from fun _ mem z => fresh (z ▸ mem))⟩
      have z := nd.length_le_card.trans ((Fintype.card_subtype_le _).trans B.index)
      simpa using z
    have dim : num b "d" = d := (same "d" (by simp [Protected]) 0 0).trans B.dim
    have word : bitsOK p.W (load b i) := by rw [loaded];exact B.word u
    have values (j : ℕ) : cand b i j = cand a i j := same "2/candidate" (by simp [Protected]) i j
    obtain ⟨v,run,vf,vr,time,sz,m,z,stable⟩ := positive B.cap dim e.size len ok word
      (fun j hj => by rw [values];exact B.fit u _ hj)
    refine ⟨v,run,same.trans vf,vr.trans reply,time.trans remain,l++[k],
      e.add fresh sz (by rw [m];exact w) ?_ stable,?_⟩
    · intro j
      rw [z j j.isLt,values]
      exact B.position u j
    · intro j
      rw [List.mem_append,List.mem_singleton,all,Nat.lt_succ_iff_lt_or_eq,id,Subtype.ext_iff]
  · refine ⟨_,rejected ok,same.trans (privateSet _ (by simp [Protected]) _),reply,remain,l,
      ⟨e.nodup,e.size,e.atRow⟩,?_⟩
    intro k
    rw [all,Nat.lt_succ_iff_lt_or_eq,id]
    have neq : k.val ≠ order u := by
      intro eq
      have hp := k.property
      rw [eq,← w] at hp
      exact ok (by exact_mod_cast hp)
    simp [neq]

theorem compact (B : Buffer p a h order μ f) :
    ∃ v, Front p Walk.packCloud a v ∧ FrameEq a.mem.heap v.mem.heap ∧
      num v "remain" = num a "remain" ∧ Holds v h μ.onSupport (fun k => f k.val) := by
  have init : Runs p (set "size" 0) a (a.set "size" 0) := .set rfl (fit_zero _)
  have e : Seen a h order μ f 0 (a.set "size" 0) :=
    ⟨privateSet _ (by simp [Protected]) _,rfl,rfl,[],⟨by simp,rfl,by simp⟩,by simp⟩
  have n : ⌊val (a.set "size" 0).mem (r "col")⌋₊ = Fintype.card I := by
    change ⌊num a "col"⌋₊ = _
    rw [B.cols,Nat.floor_natCast]
  obtain ⟨v,run,frame,_,rem,l,entries,full⟩ := iterate n B.amount e
    (s:="a") (c:=compactBody) (fun _ hi _ c => step B hi c)
  exact ⟨v,.cons init (.cons run .nil),frame,rem,l,entries,fun i => (full i).mpr (Fin.isLt _)⟩

end FixedPoint.Online.Proof.Cells
