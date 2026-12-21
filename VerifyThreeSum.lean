import CodewithProve.ThreeSum

open ThreeSum

#guard run #[-1, 0, 1, 2, -1, -4] == [(-1, 0, 1), (-1, -1, 2)]
#guard run #[0, 0, 0] == [(0, 0, 0)]
#guard run #[0, 0] == []
#guard run #[-2, 1, 1] == [(-2, 1, 1)]
#guard run #[-1, -1, 2] == [(-1, -1, 2)]
#guard run #[] == []

-- Audit the theorem's assumptions; no sorryAx or user-defined axioms.
#print axioms ThreeSum.implementation_correct
