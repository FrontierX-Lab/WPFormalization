import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCircleTrace
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedExteriorTrace
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedSaddleTrace

/-! The analytic correction is the sum of the same four traced Cauchy terms. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open AddCircle Filter MeasureTheory PainleveCauchyActual
open scoped Topology

/-- The complete analytic correction decomposes into the exact four
Cauchy terms with their strong diagonal traces. -/
theorem kapaevMixedPhysicalCauchy_eq_traced_sum (a ρ : ℝ) (f : KapaevMixedDensity) (z : ℂ) :
    kapaevMixedPhysicalCauchy a ρ f z =
      kapaevMixedCircleCauchy a ρ f z +
        kapaevMixedExteriorCauchy a 1 ρ f.1.2.1 z +
        kapaevMixedExteriorCauchy a (-1) ρ f.1.2.2 z +
        kapaevMixedSaddleCauchy a f z := by
  unfold kapaevMixedPhysicalCauchy kapaevMixedCircleCauchy kapaevMixedExteriorCauchy
    kapaevMixedSaddleCauchy
  simp only [mul_add, add_assoc]
  rfl

end WP.Analysis.PainleveKapaevSaddleActual
