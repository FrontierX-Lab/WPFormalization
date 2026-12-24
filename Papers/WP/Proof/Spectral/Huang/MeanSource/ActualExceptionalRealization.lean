import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualExceptionalData
import Papers.WP.Proof.Spectral.Huang.Classical.HuangWeightedExtensionClassical

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanSource
open WP.External CriticalMeanProof MeasureTheory Polynomial Set

/-- Genuine normal source existence, transported from the independent
original fixed-n Huang construction. The TYPE contains only the actualκ
characterization; the VALUE honestly uses registered classical inputs. -/
theorem exists_actual_exceptional_realization {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    Nonempty (ActualExceptionalRealization G H A b) := by
  let D := sourceWeightedExtension G H A b
  let M := sourceExceptionalMeasure G H A b
  let E : ActualWeightedExtension G H A b :=
    { exponent := D.exponent
      exponent_pos := D.exponent_pos
      normConstant := D.normConstant
      normConstant_nonneg := D.normConstant_nonneg
      functional := D.functional
      polynomial := D.polynomial_actual
      continuity := D.continuity }
  refine ⟨{ extension := E
            eta := M.eta
            locallyFinite := M.locallyFinite
            regular := M.regular
            supported := M.supported
            weighted := ?_ }⟩
  intro ξ hξ
  exact M.weighted ξ hξ

end WP.V5.Spectral.CriticalMeanSource
