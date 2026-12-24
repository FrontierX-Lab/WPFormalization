import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleMetric

/-! The exact curvature identity for the real logarithm of the lifted density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem half_identity {z w : ℂ} {a : ℝ}
    (h : 2 * a * z.im ^ 2 = Complex.normSq w) :
    (a : ℂ) * ((z - conj z) * (z - conj z)) = -2 * (w * conj w) := by
  rw [Complex.normSq_apply] at h
  apply Complex.ext
  · simp
    linear_combination 2 * h
  · simp
    ring

theorem half_separated {z : ℂ} (h : 0 < z.im) : z - conj z ≠ 0 := by
  intro he
  have hi := congrArg Complex.im (sub_eq_zero.mp he)
  rw [Complex.conj_im] at hi
  linarith

def DevelopingMetric (z : E × E) (φ : E → ℝ) (x : E) : Prop :=
  ∃ g : E → ℂ, ∀ᶠ y in 𝓝 x, SmoothAt g y ∧ 0 < (g y).im ∧
    dz (mirror z) g y = 0 ∧
    2 * Real.exp (φ y) * (g y).im ^ 2 = Complex.normSq (dz z g y)

theorem liouville_of_developing {z : E × E} {φ : E → ℝ} {x : E}
    (hs : ContDiff ℝ ∞ φ) (h : DevelopingMetric z φ x) : Equation z (asComplex φ) x := by
  obtain ⟨g,hg⟩ := h
  have hf : ∀ y, SmoothAt (asComplex φ) y := fun y => asComplex_smooth hs.contDiffAt
  refine ⟨Eventually.of_forall hf,Eventually.of_forall (fun y => Complex.conj_ofReal _),?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hg] with y hy
  apply metric_equation (Eventually.of_forall hf) (hy.mono fun _ ht => ht.1)
    (hy.mono fun _ ht => ht.2.2.1) (half_separated hy.self_of_nhds.2.1)
  filter_upwards [hy] with p hp
  rw [Pi.mul_apply,area_ofReal]
  exact half_identity hp.2.2.2

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
