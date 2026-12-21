import CodewithProve.ThreeSumComplexity

open ThreeSum ThreeSum.Complexity

-- Small execution checks complement the universal proofs.
#guard (runTimed #[]).1 == run #[]
#guard work #[] == 2
#guard (runTimed #[-1, 0, 1, 2, -1, -4]).1 == run #[-1, 0, 1, 2, -1, -4]
#guard (runTimed #[0, 0, 0]).1 == [(0, 0, 0)]
#guard work #[0, 0, 0] ≤ 32 * (3 * 3)
#guard (hardInput 2 0).size == 10
#guard (witnesses 2).length == 4
#guard (witnesses 3).length == 9
#guard (run (hardInput 3 2)).length ≥ 9

#check current_algorithm_quadratic_upper
#check runTimed_value
#check every_correct_solver_quadratic_lower
#check no_subquadratic_correct_solver
#check current_algorithm_optimal

-- Audits must contain no sorryAx or new assumptions beyond standard logic.
#print axioms current_algorithm_quadratic_upper
#print axioms every_correct_solver_quadratic_lower
#print axioms no_subquadratic_correct_solver
#print axioms current_algorithm_optimal
