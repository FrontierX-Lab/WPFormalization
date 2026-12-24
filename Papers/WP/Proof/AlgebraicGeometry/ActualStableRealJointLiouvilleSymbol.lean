import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvillePotential

/-! Construct the relative symbol and verify its curvature from local metric data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative


open ComplexEtale

variable {d : ℕ} {p : Model d} {h : Model d → ℝ}
    {ι : Type} [Fintype ι] {C : Relative.Cover ι (Hermitian.J d) p}
    {φ : ι → Model d × ℂ → ℝ} (hs : ∀ i, ContDiff ℝ ∞ (φ i))
    (ht : Transition C φ) {f g : Relative.Field C} (hf : SectionPair φ f g)

def heightSymbol : Relative.Symbol (localHeight complex_square hs ht f g) p where
  Index := ι
  finite := inferInstance
  cover := C
  first := f
  second := g
  curvature := canonical complex_square hs ht
  separate := canonical_separate complex_square hs ht hf
  incoming := fun _ => 1
  analytic := analyticAt_const
  nonzero := one_ne_zero
  energy := Eventually.of_forall fun y => by simp [localHeight]

variable {c : Model d → ℂ} (hc : AnalyticAt ℂ c p) (hn : c p ≠ 0)
    (he : ∀ᶠ y in 𝓝 p,
      localHeight complex_square hs ht f g y = h y + Real.log (Complex.normSq (c y)))

def metricSymbol : Relative.Symbol h p where
  Index := ι
  finite := inferInstance
  cover := C
  first := f
  second := g
  curvature := canonical complex_square hs ht
  separate := canonical_separate complex_square hs ht hf
  incoming := c
  analytic := hc
  nonzero := hn
  energy := he

theorem metric_hyperbolic
    (hm : ∀ i z, locus C i z → HalfPlaneMetric (φ i) (p, z)) :
    let S := metricSymbol hs ht hf hc hn he
    letI := S.finite
    Hyperbolic S.curvature φ :=
  canonical_hyperbolic complex_square hs ht hm

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
