import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualWholeWeakDensity
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ClampedHarmonicEnergyIntegral

/-! Each genuine embedded primitive period cell has exactly the full
physical conductance energy of the constructed trial. The actual global
weak gradient is identified locally by uniqueness of the original IBP. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open ConvexDomain WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCompactCore
open Axial Axial.Classification Axial.CyclicCoordinates

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

omit [DiscreteTopology Gamma] in
theorem actualPrimitiveFermiChart_inverse_frame (c : Classes.Primitive Gamma) (p : Plane) :
    (actualPrimitiveFermiChart Gamma c).symm p =
      classAxisFrame Gamma c • fermiPoint p.1 (Classes.length Gamma c * p.2) := by
  simpa only [actualCutLiftFermiChart_symm, actualCutLiftFrame, Subgroup.coe_one,
    one_smul, one_mul, classAxisFrame] using actualCutLiftFermiChart_symm_frame Gamma c 1 p

variable (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

def actualStarTrialEnergyCell (R : F → ℝ) (c : F) : Set ℍ :=
  (actualPrimitiveFermiChart Gamma c.val).symm '' cylinderCell (-R c - 1) (R c + 1)

omit [DiscreteTopology Gamma] in
theorem actualStarTrialEnergyCell_measurable (R : F → ℝ) (c : F) :
    MeasurableSet (actualStarTrialEnergyCell Gamma F R c) :=
  (actualPrimitiveFermiChart Gamma c.val).symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Icc)

omit [DiscreteTopology Gamma] in
theorem actualStarTrialEnergyCell_frame (R : F → ℝ) (c : F) :
    actualStarTrialEnergyCell Gamma F R c =
      (fun z : ℍ => classAxisFrame Gamma c.val • z) ''
        actualFermiCell (Classes.length Gamma c.val) (-R c - 1) (R c + 1) := by
  unfold actualStarTrialEnergyCell actualFermiCell
  rw [image_image]
  exact Set.EqOn.image_eq fun p _ => actualPrimitiveFermiChart_inverse_frame Gamma c.val p

omit [DiscreteTopology Gamma] in
theorem actualStarTrialEnergyCell_subset_patch (R : F → ℝ) (c : F) :
    ∀ z ∈ actualStarTrialEnergyCell Gamma F R c,
      (z.re, z.im) ∈ actualStarTrialCollarPatch Gamma F R c := by
  rintro _ ⟨p, hp, rfl⟩
  let ell := Classes.length Gamma c.val
  let A := classAxisFrame Gamma c.val
  have hm := fermiPlane_maps_strip ell (-R c - 1) (R c + 1)
    (Classes.length_pos Gamma c.val).ne' hp.1
  have hcoords : (((actualPrimitiveFermiChart Gamma c.val).symm p).re,
      ((actualPrimitiveFermiChart Gamma c.val).symm p).im) = moebiusPlane A (fermiPlane ell p) := by
    rw [show fermiPlane ell p = ( (fermiPoint p.1 (ell * p.2)).re,
      (fermiPoint p.1 (ell * p.2)).im) from rfl, moebiusPlane_actual,
      actualPrimitiveFermiChart_inverse_frame]
  rw [hcoords]
  refine ⟨moebiusPlane_maps_upper A hm.1, ?_⟩
  change moebiusPlane A⁻¹ (moebiusPlane A (fermiPlane ell p)) ∈
    physicalFermiStrip ell (-R c - 1) (R c + 1)
  rw [moebiusPlane_inv A _ hm.1]
  exact hm

theorem actualGlobalStarTrial_cell_energy (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (hwidth : ∀ c, R c + 1 ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (a : Components Gamma F → ℂ) (Gx Gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a)) Gx Gy)
    (c : F) :
    actualWeakPieceEnergy (actualStarTrialEnergyCell Gamma F R c) Gx Gy =
      ENNReal.ofReal (conductance (Classes.length Gamma c.val) (R c) *
        ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) := by
  let W := actualStarTrialCollarPatch Gamma F R c
  have hW : IsOpen W := isOpen_framedOpenSet _ (isOpen_physicalFermiStrip _ _ _)
  have he := weakGradientOn_unique hW (weakGradientOn_mono (fun _ hx => hx.1) hw)
    (actualGlobalStarTrial_collar_weak Gamma F hs hd R hR hwidth a c)
  have hx := (ae_restrict_iff' hW.measurableSet).mp he.1
  have hy := (ae_restrict_iff' hW.measurableSet).mp he.2
  have hup := upperHalfPlane_ae_of_plane_ae (hx.and hy)
  have heq : actualWeakPieceEnergy (actualStarTrialEnergyCell Gamma F R c) Gx Gy =
      actualWeakPieceEnergy (actualStarTrialEnergyCell Gamma F R c)
        (actualStarTrialCollarDX Gamma F hs hd R a c)
        (actualStarTrialCollarDY Gamma F hs hd R a c) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hup,
      ae_restrict_mem (actualStarTrialEnergyCell_measurable Gamma F R c)] with z hz hzS
    rw [hz.1 (actualStarTrialEnergyCell_subset_patch Gamma F R c z hzS),
      hz.2 (actualStarTrialEnergyCell_subset_patch Gamma F R c z hzS)]
  rw [heq, actualStarTrialEnergyCell_frame]
  have hframe : classAxisFrame Gamma c.val =
      conjugator (classDeck Gamma c.val) (classDeck_hyperbolic Gamma c.val) := rfl
  have hmodel := actual_cyclic_weak_energy_eq (classDeck Gamma c.val)
    (classDeck_hyperbolic Gamma c.val)
    (-R c - 1) (R c + 1) (clampedComplexHarmonicDX (R c)
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1))
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1)))
    (clampedComplexHarmonicDY (R c)
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1))
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1)))
  rw [original_class_deck_length] at hmodel
  simpa only [actualStarTrialCollarDX, actualStarTrialCollarDY, hframe] using hmodel.trans
    (clamped_harmonic_physical_energy_exact _ _ (Classes.length_pos Gamma c.val) (hR c) _ _)

end WP.V5.Stage1.FermiCollar
