import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.CountBound
import Papers.WP.Proof.Geometry.ActualCompleteGeometricPrimitiveCount

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.OrbitalGaussian
open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.CompleteFiniteType

lemma actual_complete_area_ge_one (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ≠⊤) : 1≤(OrbitSurface.area Γ univ).toReal := by
  have hn : 1≤(negativeEuler Γ hf : ℝ) := by
    exact_mod_cast negativeEuler_pos Γ hf
  rw [geometric_gauss_bonnet Γ hf,ENNReal.toReal_ofReal (by positivity)]
  calc
    (1 : ℝ)≤2*Real.pi := by linarith [Real.pi_gt_three]
    _ ≤ 2*Real.pi*(negativeEuler Γ hf : ℝ) := le_mul_of_one_le_right (by positivity) hn

/-- The original genuine complete surface, full primitive catalogue and
actual area, with ONE constant before the group and every length. -/
theorem actual_complete_primitive_count_linear_exp :
    ∃C : ℝ,0<C ∧ ∀(Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (hf : OrbitSurface.area Γ univ≠⊤),∀L : ℝ,0≤L →
      ((ActualSurface.shortClassesOfFiniteArea Γ hf L).card : ℝ)≤
        C*(OrbitSurface.area Γ univ).toReal*Real.exp L := by
  obtain ⟨C,hC,hcount⟩:=primitiveCountBound_linear_exp
  refine ⟨C,hC,?_⟩
  intro Γ _ _ hf L hL
  have hp:=ActualSurface.actual_short_card_bound_area Γ hf L
  exact (show ((ActualSurface.shortClassesOfFiniteArea Γ hf L).card : ℝ)≤
      (WP.Critical.PrimitivePacking.primitiveCountBound (OrbitSurface.area Γ univ).toReal L : ℝ) by
      exact_mod_cast hp).trans
        (hcount _ (actual_complete_area_ge_one Γ hf) L hL)

end WP.V5.Stage1.OrbitalGaussian
