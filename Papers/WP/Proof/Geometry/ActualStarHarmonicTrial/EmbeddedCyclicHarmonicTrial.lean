import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualCyclicHarmonicTrial
import Papers.WP.Proof.Geometry.ActualSimpleCollarEmbedding

/-! The constructed harmonic trial is a function on the actual ambient
simple-collar image. The original cyclic inclusion's proved open embedding
supplies its inverse; no surrogate product surface or inverse field is used. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    [DiscreteTopology (Subgroup.zpowers (gamma : SL(2, ℝ)))]

def actualStandardCyclicCollarImage : Set (OrbitSurface Gamma) :=
  range (fun x : cyclicTube gamma hgamma
      (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) =>
    cyclicInclusion Gamma gamma x.val)

def actualEmbeddedHarmonicTrial (R : ℝ) (p q : ℂ)
    (y : actualStandardCyclicCollarImage Gamma gamma hgamma) : ℂ :=
  actualCyclicHarmonicTrial gamma hgamma R p q
    (((simple_lift_cyclic_collar_isOpenEmbedding
      Gamma f hf F hF gamma hend hgamma).toIsEmbedding.toHomeomorph.symm y).val)

theorem actualEmbeddedHarmonicTrial_value (R : ℝ) (p q : ℂ)
    (x : cyclicTube gamma hgamma (Real.arsinh (1 / Real.sinh (translationLength gamma / 2)))) :
    actualEmbeddedHarmonicTrial Gamma f hf F hF gamma hend hgamma R p q
        ⟨cyclicInclusion Gamma gamma x.val, ⟨x, rfl⟩⟩ =
      actualCyclicHarmonicTrial gamma hgamma R p q x.val := by
  unfold actualEmbeddedHarmonicTrial
  exact congrArg (fun z => actualCyclicHarmonicTrial gamma hgamma R p q z.val)
    ((simple_lift_cyclic_collar_isOpenEmbedding
      Gamma f hf F hF gamma hend hgamma).toIsEmbedding.toHomeomorph_symm_apply x)

theorem actualEmbeddedHarmonicTrial_continuous (R : ℝ) (hR : 0 < R) (p q : ℂ) :
    Continuous (actualEmbeddedHarmonicTrial Gamma f hf F hF gamma hend hgamma R p q) :=
  (actualCyclicHarmonicTrial_continuous gamma hgamma R hR p q).comp
    (continuous_subtype_val.comp
      (simple_lift_cyclic_collar_isOpenEmbedding
        Gamma f hf F hF gamma hend hgamma).toIsEmbedding.toHomeomorph.symm.continuous)

end WP.V5.Stage1.FermiCollar
