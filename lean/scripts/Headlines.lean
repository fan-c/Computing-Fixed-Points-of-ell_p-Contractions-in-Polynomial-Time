import FixedPoint
import Machine

/-! The main statements, printed in full, and their axioms. -/

set_option pp.proofs false

-- Theorem 1 of docs/algorithm.pdf: p = 1 on a four-tape oracle machine.
#check @FixedPoint.Binary.signedLP
-- Theorem 2: each fixed rational p > 1.
#check @FixedPoint.Binary.finiteLP
-- Proposition 3: the exact LP oracle quantified over above exists.
#check @PolyOracle.LP.solver_nonempty

-- The definitions these statements rely on.
#print FixedPoint.Binary.Certified
#print FixedPoint.ServiceBridge.Rounds
#print FixedPoint.ServiceBridge.service
#print FixedPoint.Binary.Machine
#print FixedPoint.Online.Input
#print FixedPoint.One.Input
#print FixedPoint.Problem
#print FixedPoint.dp
#print FixedPoint.InCube

-- The rational algorithms in the arithmetic model, with explicit counts.
#check @FixedPoint.Review.solution_source

#print axioms FixedPoint.Binary.signedLP
#print axioms FixedPoint.Binary.finiteLP
#print axioms PolyOracle.LP.solver_nonempty
#print axioms FixedPoint.Review.solution_source
