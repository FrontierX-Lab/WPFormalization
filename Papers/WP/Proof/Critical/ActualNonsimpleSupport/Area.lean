import Papers.WP.Proof.External.NonsimpleAreaContainer
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.AreaMonotonicity

/-! OWN physical area bound for the genuinely constructed original support.
The ordinary source returns only an unrelated normal container; actual
minimality and area monotonicity supply the paper-specific identification. -/
noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NonsimpleArea
open Set WP.V5.Local WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Stage1.PrimitiveNetwork

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (γ : B.curves.Primitive)

/-- The actual same-source minimal support has physical area at most FOUR
times its ORIGINAL primitive length. No own area result is an input. -/
theorem actualNonsimpleSupport_area_le (hns : ¬SimpleTrace B γ) :
    (actualNonsimpleSupport B hc l γ hns).piece.model.surface.area univ ≤
      ENNReal.ofReal (4 * B.curves.length γ) := by
  obtain ⟨Q, R, hcont, harea⟩ := Classical.small_area_container B hc γ hns
  exact (actualNonsimpleSupport_area_le_container B hc l γ hns Q R hcont).trans harea

theorem actualNonsimpleSupport_area_toReal_le (hns : ¬SimpleTrace B γ) :
    ((actualNonsimpleSupport B hc l γ hns).piece.model.surface.area univ).toReal ≤
      4 * B.curves.length γ := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (actualNonsimpleSupport_area_le B hc l γ hns)
  have hnon : 0 ≤ 4 * B.curves.length γ := by
    exact mul_nonneg (by norm_num) (B.curves.representative γ).period_pos.le
  simpa only [ENNReal.toReal_ofReal hnon] using h

end WP.V5.Stage1.NonsimpleArea
