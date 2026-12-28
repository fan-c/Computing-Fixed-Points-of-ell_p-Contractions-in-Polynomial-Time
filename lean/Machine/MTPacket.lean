import Machine.MTStorage

namespace FixedPoint.Binary

open Online
variable {K : ℕ} {s t : Online.State} {m : Mem} {f : Online.Frame} {ts : List Online.Frame}
    {q : Request} {x : Input}

variable {r y : List ℚ}


def code {A : Type} [Form A] (x : A) := (form x).bits
def exchange (p : Check.Exchange) := (code p.1,code p.2)

def loadB := takeValue ;;ₜ scan .none
def talk := loadB ;;ₜ .exchange ;;ₜ prependB ;;ₜ push true ;;ₜ push true
def activeBody := pop ;;ₜ Cmd.branch test (dropTrue ;;ₜ talk) (pop ;;ₜ pop ;;ₜ push true)
def react := pop ;;ₜ Cmd.branch test activeBody nop

theorem loadB_go (a : Tree) (z : Word) :
    Go loadB (fresh (a.bits++z)) ⟨z,a.bits,[],[]⟩ (9*a.size+7) :=
  ((duplicateToB a z).thenRun (scanAll .none a z a.bits [])).up (by omega)

theorem talk_go (q : Request) (r : List ℚ) (z : Word) :
    Exec talk (fresh (code q ++ z)) (fresh (true :: true :: (code r ++ z)))
      [exchange (q,r)] (9*mass q + 6*mass r + 13) := by
  have port : Exec .exchange ⟨z,code q,[],[]⟩ ⟨z,code r,[],[]⟩ [exchange (q,r)] 0 :=
    Exec.ask
  have a := (prepend (code r) z).thenRun ((Go.pushBit _ true).thenRun (Go.pushBit _ true))
  apply Exec.up (Exec.seq (loadB_go (form q) z) (Exec.seq port a))
  unfold mass code Tree.size
  omega

def liveTape (x : Input) (s : Online.State) := fresh (true :: (encoded x s).bits)
def finalTape (y : List ℚ) := fresh (false :: code y)
def eventTape (x : Input) (e : Event) := fresh (eventCode x e).bits

theorem react_next (x : Input) (s : Online.State) :
    Go react (eventTape x (.next s)) (liveTape x s) 12 := by
  let z := (encoded x s).bits
  have a := (Go.popBit false (false::z)).thenRun
    ((Go.popBit false z).thenRun (Go.pushBit _ true))
  have b : Go activeBody (fresh (true::false::false::z)) (liveTape x s) 9 :=
    (Go.popBit true _).thenRun (Exec.no rfl a)
  exact (Go.popBit true _).thenRun (Exec.yes rfl b)

theorem react_result (x : Input) (y : List ℚ) :
    Go react (eventTape x (.result y)) (finalTape y) 5 :=
  (Go.popBit true _).thenRun (Exec.no rfl (Go.idle _))

theorem react_ask (x : Input) (q : Request) (h : respond K K t r = some s) :
    Exec react (eventTape x (.ask q t)) (liveTape x s) [exchange (q,r)]
      (9*mass q+6*mass r+25) := by
  unfold respond at h
  split at h
  · cases h
    let z := code (saved x t)
    have a := (talk_go q r z)
    have b := Exec.seq (stripTrue (code q++z)) a
    have c := Exec.seq (Go.popBit true _)
      (Exec.yes (p:=test) (y:=pop ;;ₜ pop ;;ₜ push true) rfl b)
    have d := Exec.seq (Go.popBit true _)
      (Exec.yes (p:=test) (y:=nop) rfl c)
    exact d.up (by omega)
  contradiction

end FixedPoint.Binary
