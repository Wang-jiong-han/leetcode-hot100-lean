import CodewithProve.Hot100
import Std
import CodewithProve.ThreeSum
import CodewithProve.ThreeSumComplexity
import CodewithProve.ThreeSumLowerBound
import CodewithProve.ThreeSumDecisionLowerBound

namespace CodewithProve

theorem add_zero_verified (n : Nat) : n + 0 = n := by
  rfl

def answer : Nat := 6 * 7

end CodewithProve
