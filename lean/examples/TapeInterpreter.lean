import FixedPoint
import Machine
import Legacy
open FixedPoint.TM

namespace CheckBinary

def sample : List Op :=
  [.load 0,.lit 2,.bin .mul,.save,.load 19,.lit 3,.bin .eq,.check true,
   .receive 0 [19] 19,.load 38,.round true,.lit 3,.power true 3,.save]

def demo (request : ℚ) : Machine := binary 8 64 sample
  ⟨pack 8 (3/2),[],[⟨0,pack 8 request,pack 8 (5/4)⟩]⟩

def result := drive 8 64 14 (demo 3)

#eval result.map fun v =>
  (v.visits,v.copies,v.final.heap.length,output 8 64 (fields 64 [57]) v.final 0)
#guard (result.map (fun v => v.visits)) == some 17
#guard (result.bind fun v => output 8 64 (fields 64 [57]) v.final 0) == some 8
#guard (drive 8 64 14 (demo 4)).isNone
#guard (drive 8 64 13 (demo 3)).isNone
#guard (drive 8 64 1 (binary 8 64 [.load 1] ⟨pack 8 2,[],[]⟩)).isNone
#guard (drive 8 64 2 (binary 8 64 [.lit 1,.check false] ⟨[],[],[]⟩)).isNone
#guard (drive 8 64 1 (binary 8 64 [.lit 257] ⟨[],[],[]⟩)).isNone
#guard (drive 8 64 1 ⟨[false],[],[],[]⟩).isNone
#guard (parse 8 (pack 8 (-7/5))) == some (-7/5,[])
#guard (rows 2 3) == [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)]
#guard ((route 5 ⟨[false,false,true,true,true],[false,true,false,false,true],[]⟩).map
  (fun v => v.dest)) == some [true,false,false]

def calculate (a b : ℚ) (ops : List Op) : Option ℚ := do
  let h := pack 8 a ++ pack 8 b
  let prog := ops ++ [.save]
  let z ← drive 8 64 prog.length (binary 8 64 prog ⟨h,[],[]⟩)
  output 8 64 (fields 64 [38]) z.final 0

def checkBin (o : FixedPoint.Tariff.Bin) (a b expected : ℚ) : Bool :=
  calculate a b [.load 0,.load 19,.bin o] == some expected

#guard checkBin .add (-3/2) (2/3) (-5/6)
#guard checkBin .sub (-3/2) (2/3) (-13/6)
#guard checkBin .mul (-3/2) (2/3) (-1)
#guard checkBin .div (-3/2) (2/3) (-9/4)
#guard checkBin .div (-3/2) 0 0
#guard checkBin .max (-3/2) (2/3) (2/3)
#guard checkBin .min (-3/2) (2/3) (-3/2)
#guard checkBin .le (1/3) (2/6) 1
#guard checkBin .lt (1/3) (2/6) 0
#guard checkBin .eq (1/3) (2/6) 1
#guard checkBin .and 0 1 0
#guard checkBin .or 0 1 1
#guard calculate (7/3) 0 [.load 0,.round false] == some 2
#guard calculate (-7/3) 0 [.load 0,.round true] == some 0
#guard calculate (-3/2) 0 [.load 0,.power false 3] == some (-27/8)
#guard calculate 0 0 [.load 0,.load 19,.power true 0] == some 1
#guard (calculate 2 1 [.load 0,.load 19,.power true 2]).isNone
#guard (calculate 16 0 [.load 0,.power false 3]).isNone
#guard (calculate 1 0 [.bin .div]).isNone
#guard calculate 0 3 [.load 0,.check false,.load 19] == some 3

def echo (tag : ℕ) (len : ℕ) (q : ℚ) :=
  drive 8 64 1 (binary 8 64 [.receive 6 [19,0] len]
    ⟨pack 8 (1/2) ++ pack 8 (3/4),[],[⟨tag,pack 8 q ++ pack 8 (1/2),pack 8 1⟩]⟩)
#guard (echo 6 19 (3/4)).isSome
#guard (echo 5 19 (3/4)).isNone
#guard (echo 6 18 (3/4)).isNone
#guard (echo 6 19 (1/2)).isNone

end CheckBinary
