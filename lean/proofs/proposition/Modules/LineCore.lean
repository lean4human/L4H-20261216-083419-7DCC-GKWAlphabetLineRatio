import Target

namespace LineRatio
noncomputable def Z (q d : ℕ) (S : Set (GKWPoint q d)) : ℝ :=
  (gkwPartitions q d {1} S).ncard

def faces (q d r : ℕ) := {B : Set (GKWPoint q d) | gkwCube B r}

noncomputable def W (q d : ℕ) : ℝ :=
  (Z q d Set.univ) ^ ((1:ℝ) / (q:ℝ)^d)
end LineRatio
