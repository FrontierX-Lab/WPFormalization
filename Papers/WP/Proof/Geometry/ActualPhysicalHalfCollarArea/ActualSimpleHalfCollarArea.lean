import Papers.WP.Proof.Geometry.ActualPhysicalHalfCollarArea.ActualTrimmingRadius
import Papers.WP.Proof.Geometry.ActualSimpleCollarEmbedding

/-! Genuine simple-loop collars in the SAME actual ambient quotient. Standard
collar injectivity is supplied by the original simple loop, not by a new
injectivity field. The positive half is not yet identified with a cut side. -/

noncomputable section

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry

theorem actual_closed_half_cell_subset_cyclic_tube (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) [DiscreteTopology (Subgroup.zpowers A)]
    (R w : ℝ) (hRw : R < w) :
    OrbitSurface.projection (Subgroup.zpowers A) '' axialClosedHalfCollarCell A hA R ⊆
      cyclicTube A hA w := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  change infDist _ _ < w
  rw [infDist_cyclic_axis]
  have hc := congrArg (fun q : Plane => Real.sinh q.1)
    (axialFermiChart_formula A hA ((axialFermiChart A hA).symm p))
  rw [Homeomorph.apply_symm_apply] at hc
  dsimp only at hc
  rw [Real.sinh_arsinh] at hc
  rw [← hc, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hp.1.1), Real.arsinh_sinh]
  exact hp.1.2.trans_lt hRw

theorem actual_simple_half_collar_area (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (gamma : Γ) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (R : ℝ) (hR : 0 ≤ R)
    (hRw : R < Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' axialClosedHalfCollarCell gamma hgamma R) =
      ENNReal.ofReal (translationLength gamma * Real.sinh R) := by
  let _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers (gamma : SL(2, ℝ))) :=
    cyclic_discreteTopology gamma hgamma
  let _cyclicFree : IsCancelSMul (Subgroup.zpowers (gamma : SL(2, ℝ))) ℍ :=
    cyclic_isCancelSMul gamma hgamma
  have hi := simple_lift_cyclicInclusion_injOn Γ f hf F hF gamma hend hgamma
  have ht := actual_closed_half_cell_subset_cyclic_tube gamma hgamma R _ hRw
  have hsub : axialClosedHalfCollarCell gamma hgamma R ⊆
      axialFermiPeriodCell gamma hgamma (-1) (R + 1) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩, rfl⟩
  have hinj : InjOn (OrbitSurface.projection Γ) (axialClosedHalfCollarCell gamma hgamma R) := by
    intro x hx y hy hxy
    have he : OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) x =
        OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) y :=
      hi (ht ⟨x, hx, rfl⟩) (ht ⟨y, hy, rfl⟩) hxy
    exact axialFermiPeriodCell_projection_injective gamma hgamma (-1) (R + 1)
      (hsub hx) (hsub hy) he
  have hm : MeasurableSet (axialClosedHalfCollarCell gamma hgamma R) :=
    (axialFermiChart gamma hgamma).symm.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Icc.prod measurableSet_Ico)
  rw [OrbitSurface.area_image Γ hm hinj]
  exact actual_closed_half_collar_cell_volume gamma hgamma R hR

theorem actual_simple_trimmed_half_collar_area (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (gamma : Γ) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (b : ℝ) (hb : translationLength gamma < b)
    (hwidth : physicalTrimmingRadius (translationLength gamma) b <
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' axialClosedHalfCollarCell gamma hgamma
      (physicalTrimmingRadius (translationLength gamma) b)) =
        ENNReal.ofReal (Real.sqrt (b ^ 2 - translationLength gamma ^ 2)) := by
  rw [actual_simple_half_collar_area Γ f hf F hF gamma hend hgamma _
    (physicalTrimmingRadius_pos _ b (translationLength_pos gamma hgamma) hb).le hwidth,
    physical_trimmed_half_area_eq _ b (translationLength_pos gamma hgamma) hb.le]

end WP.V5.Stage1.FermiCollar
