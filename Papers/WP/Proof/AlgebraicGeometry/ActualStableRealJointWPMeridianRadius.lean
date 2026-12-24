import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianSpin

/-! Continuous radial rescaling inside the unit circle with a linear core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

def gain (a b x : ℝ) : ℝ :=
  (b - a + (1-b) * max a (min 1 x)) / ((1-a) * max a (min 1 x))

theorem gain_continuous {X : Type*} [TopologicalSpace X] {a b x : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x)
    (h : ∀ y, a y ∈ Ioo 0 1) : Continuous fun y => gain (a y) (b y) (x y) := by
  have hc := ha.max ((continuous_const (y := (1:ℝ))).min hx)
  exact ((hb.sub ha).add ((continuous_const.sub hb).mul hc)).div
    ((continuous_const.sub ha).mul hc) (fun y => (mul_pos (sub_pos.mpr (h y).2)
      (lt_max_of_lt_left (h y).1)).ne')

variable {a b x : ℝ}

theorem gain_small (ha : a ∈ Ioo 0 1) (b : ℝ) (hx : x ≤ a) : gain a b x = b/a := by
  have h0 := ha.1.ne'
  have h1 := (sub_pos.mpr ha.2).ne'
  rw [gain,max_eq_left ((min_le_right _ _).trans hx)]
  field_simp
  ring

theorem gain_large (ha : a ∈ Ioo 0 1) (b : ℝ) (hx : 1 ≤ x) : gain a b x = 1 := by
  rw [gain,min_eq_left hx,max_eq_right ha.2.le]
  exact (div_eq_one_iff_eq (by simpa using (sub_pos.mpr ha.2).ne')).mpr (by ring)

theorem gain_mid (ha : a ∈ Ioo 0 1) (b : ℝ) (h₁ : a ≤ x) (h₂ : x ≤ 1) :
    gain a b x * x = (b-a+(1-b)*x)/(1-a) := by
  have h0 := (lt_of_lt_of_le ha.1 h₁).ne'
  rw [gain, min_eq_right h₂, max_eq_right h₁]
  field_simp

theorem gain_bounds (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (h₁ : a ≤ x) (h₂ : x ≤ 1) :
    b ≤ gain a b x * x ∧ gain a b x * x ≤ 1 := by
  rw [gain_mid ha b h₁ h₂,le_div_iff₀ (sub_pos.mpr ha.2), div_le_iff₀ (sub_pos.mpr ha.2)]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hb.2.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hb.2.le)]

theorem gain_pos (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (x : ℝ) : 0 < gain a b x := by
  rcases le_or_gt x a with h | h
  · rw [gain_small ha b h]
    exact div_pos hb.1 ha.1
  rcases le_or_gt 1 x with hx | hx
  · rw [gain_large ha b hx]
    exact zero_lt_one
  exact pos_of_mul_pos_left (hb.1.trans_le (gain_bounds ha hb h.le hx.le).1) (ha.1.trans h).le

theorem gain_inverse (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (x : ℝ) :
    gain b a (gain a b x * x) * gain a b x = 1 := by
  have hA := ha.1.ne'
  have hB := hb.1.ne'
  rcases le_or_gt x a with h | h
  · have h' : b/a * x ≤ b := (mul_le_mul_of_nonneg_left h
        (div_pos hb.1 ha.1).le).trans_eq (div_mul_cancel₀ _ hA)
    rw [gain_small ha b h,gain_small hb a h']
    field_simp
  rcases le_or_gt 1 x with hx | hx
  · rw [gain_large ha b hx,one_mul,gain_large hb a hx,mul_one]
  obtain ⟨h₁,h₂⟩ := gain_bounds ha hb h.le hx.le
  apply mul_right_cancel₀ (ha.1.trans h).ne'
  rw [mul_assoc,gain_mid hb a h₁ h₂,gain_mid ha b h.le hx.le,one_mul]
  have hC := (sub_pos.mpr ha.2).ne'
  have hD := (sub_pos.mpr hb.2).ne'
  field_simp
  ring

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
