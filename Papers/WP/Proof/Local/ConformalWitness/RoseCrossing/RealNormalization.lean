import Papers.WP.Proof.Local.ConformalWitness.RibbonOrder.CalibratedOrder
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! A genuine whole real homeomorphism calibrating three ordered points.
This is used to straighten the actual four rooted chord germs. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.RoseCrossing

/-- Two positive slopes, with the original middle point retained. -/
def normalizedCoordinate (x y z t : ℝ) : ℝ :=
  if t ≤ y then (t - y) / (y - x) else (t - y) / (z - y)

def expandedCoordinate (x y z t : ℝ) : ℝ :=
  if t ≤ 0 then t * (y - x) + y else t * (z - y) + y

theorem normalizedCoordinate_strictMono (x y z : ℝ) (hxy : x < y) (hyz : y < z) :
    StrictMono (normalizedCoordinate x y z) := by
  have ha : 0 < y - x := sub_pos.mpr hxy
  have hb : 0 < z - y := sub_pos.mpr hyz
  intro s t hst
  unfold normalizedCoordinate
  split_ifs with hs ht ht
  · exact (div_lt_div_iff_of_pos_right ha).mpr (sub_lt_sub_right hst y)
  · have hleft : (s - y) / (y - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) ha.le
    have hright : 0 < (t - y) / (z - y) := div_pos (sub_pos.mpr (lt_of_not_ge ht)) hb
    exact lt_of_le_of_lt hleft hright
  · exact False.elim (hs (hst.le.trans ht))
  · exact (div_lt_div_iff_of_pos_right hb).mpr (sub_lt_sub_right hst y)

theorem expanded_normalizedCoordinate (x y z : ℝ) (hxy : x < y) (hyz : y < z) (t : ℝ) :
    expandedCoordinate x y z (normalizedCoordinate x y z t) = t := by
  have ha : 0 < y - x := sub_pos.mpr hxy
  have hb : 0 < z - y := sub_pos.mpr hyz
  by_cases ht : t ≤ y
  · have hs : (t - y) / (y - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) ha.le
    simp only [normalizedCoordinate, ite_eq_left ht, expandedCoordinate, ite_eq_left hs,
      div_mul_cancel₀ _ ha.ne', sub_add_cancel]
  · have hs : ¬ (t - y) / (z - y) ≤ 0 := not_le.mpr (div_pos (sub_pos.mpr (lt_of_not_ge ht)) hb)
    simp only [normalizedCoordinate, ite_eq_right ht, expandedCoordinate, ite_eq_right hs,
      div_mul_cancel₀ _ hb.ne', sub_add_cancel]

theorem normalized_expandedCoordinate (x y z : ℝ) (hxy : x < y) (hyz : y < z) (t : ℝ) :
    normalizedCoordinate x y z (expandedCoordinate x y z t) = t := by
  have ha : 0 < y - x := sub_pos.mpr hxy
  have hb : 0 < z - y := sub_pos.mpr hyz
  by_cases ht : t ≤ 0
  · have hs : t * (y - x) + y ≤ y := by nlinarith
    simp only [expandedCoordinate, ite_eq_left ht, normalizedCoordinate, ite_eq_left hs,
      add_sub_cancel_right, mul_div_cancel_right₀ _ ha.ne']
  · have hs : ¬ t * (z - y) + y ≤ y := by nlinarith [lt_of_not_ge ht]
    simp only [expandedCoordinate, ite_eq_right ht, normalizedCoordinate, ite_eq_right hs,
      add_sub_cancel_right, mul_div_cancel_right₀ _ hb.ne']

/-- Actual global order homeomorphism, not an interpolation existence field. -/
def threePointOrderIso (x y z : ℝ) (hxy : x < y) (hyz : y < z) : ℝ ≃o ℝ where
  toFun := normalizedCoordinate x y z
  invFun := expandedCoordinate x y z
  left_inv := expanded_normalizedCoordinate x y z hxy hyz
  right_inv := normalized_expandedCoordinate x y z hxy hyz
  map_rel_iff' := (normalizedCoordinate_strictMono x y z hxy hyz).le_iff_le

@[simp] theorem threePointOrderIso_first (x y z : ℝ) (hxy : x < y) (hyz : y < z) :
    threePointOrderIso x y z hxy hyz x = -1 := by
  change normalizedCoordinate x y z x = -1
  rw [normalizedCoordinate, ite_eq_left hxy.le]
  apply (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mpr
  ring

@[simp] theorem threePointOrderIso_middle (x y z : ℝ) (hxy : x < y) (hyz : y < z) :
    threePointOrderIso x y z hxy hyz y = 0 := by
  simp [threePointOrderIso, normalizedCoordinate]

@[simp] theorem threePointOrderIso_last (x y z : ℝ) (hxy : x < y) (hyz : y < z) :
    threePointOrderIso x y z hxy hyz z = 1 := by
  change normalizedCoordinate x y z z = 1
  simp only [normalizedCoordinate, ite_eq_right (not_le.mpr hyz),
    div_self (sub_ne_zero.mpr hyz.ne')]

end WP.V5.Local.ConformalWitness.RoseCrossing
