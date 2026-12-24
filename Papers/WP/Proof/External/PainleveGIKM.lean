import Papers.WP.Proof.Analysis.Painleve.GIKM.ConditionalActualGIKMData
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevNumericStokesClosure

/-! The original normalized GIKM existence result from the actual numerical Stokes coefficient. -/

noncomputable section

namespace WP.External.PainleveAnalytic

open WP.Analysis.PainleveConditionalGIKM WP.Analysis.PainleveKapaevSaddleActual

@[blueprint "ext:painleve-contour"]
theorem exists_gikm_data : Nonempty GIKMData := by
  exact conditional_nonempty_gikm_data
    (actual_numerical_stokes_iff.mpr actual_original_numerical_stokes)

end WP.External.PainleveAnalytic
