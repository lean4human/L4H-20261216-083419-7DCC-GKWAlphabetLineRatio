import Target
import LineCore
import LineHolder
import LineGreedy
import LineUpper

open Filter LineRatio

theorem wishpool_solution : wishpool_target_prop := by
  intro q hq
  have fixed (d : ℕ) (hd : 0 < d) (S : Set (GKWPoint q d)) :
      Z q d S ≤ W q d ^ S.ncard := by
    have hz : 0 ≤ Z q d Set.univ := Nat.cast_nonneg _
    rw [W, ← Real.rpow_mul_natCast hz, one_div, mul_comm, ← div_eq_mul_inv]
    exact holder hq hd S
  apply conclude hq (show 0 < (2:ℝ)^(4*q^2) by positivity)
  · have high := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < q by omega)
    filter_upwards [eventually_gt_atTop 0,high.eventually (eventually_ge_atTop (4*q^2))]
      with d hd h
    exact growth hq hd h (fixed d hd)
  · intro d hd hp
    exact weighted hq hd (fixed d hd) hp
