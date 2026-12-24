import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeHorizontal

/-! The local wedge density transforms by the fibre Jacobian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open WP.Geometry.Cohomology

variable {J : E →L[ℝ] E} {x : E}
local notation "a" => ver E 1
local notation "b" => ver E Complex.I

def wedge (J : E →L[ℝ] E) (f : E × ℂ → ℝ) (A : Form (E × ℂ)) (u v : E) (p : E × ℂ) :=
  twoTwo (hessian (product J) f) (coefficients A) (hor u) (hor v) a b p

theorem Change.wedge_change (T : Change J x) {z : ℂ} (hz : z ∈ T.coord.source)
    {f g : E × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : f =ᶠ[𝓝 (x, z)] g ∘ T.F) {A B : Form (E × ℂ)}
    (h : ∀ r s, coefficients A r s (x, z) =
      coefficients B (fderiv ℝ T.F (x, z) r) (fderiv ℝ T.F (x, z) s) (T.F (x, z)))
    (u v : E) :
    wedge J f A u v (x, z) = |(fderiv ℝ T.coord z).det| * wedge J g B u v (x, T.coord z) := by
  let D := fderiv ℝ T.F (x, z)
  let W := extDeriv (dc (prodJ J) g)
  have hw : coefficients W = hessian (product J) g := read_hessian _ hg
  have hh (r s : E × ℂ) : hessian (product J) f r s (x, z) =
      coefficients W (D r) (D s) (T.F (x, z)) := by
    rw [hw]
    exact pull he hf hg (T.smooth z hz) (T.linear z hz) r s
  have hp : wedge J f A u v (x, z) =
      twoTwo (coefficients W) (coefficients B)
        (D (hor u)) (D (hor v)) (D a) (D b) (T.F (x, z)) := by
    simp only [wedge, twoTwo, hh, h]
    rfl
  rw [hp, read_wedge, T.fibre z hz, wedge, ← hw, read_wedge,
    (T.hol z hz).fderiv_restrictScalars ℝ]
  unfold D
  rw [T.normal hz, T.normal hz]
  have hv := volume_change (actualRealContinuousWedge 2 2 (W (x, T.coord z))
    (B (x, T.coord z))).toAlternatingMap (D (hor u)) (D (hor v)) (fderiv ℂ T.coord z)
  unfold D at hv
  rw [T.tangent hz, T.tangent hz] at hv
  exact hv

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
