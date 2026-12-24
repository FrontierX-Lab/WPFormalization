import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCellEnergy
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialExteriorEnergy
import Papers.WP.Proof.Spectral.Supercritical.PrimitiveFermiPeriodic.Angle

/-! The WHOLE original fundamental-domain Dirichlet energy is bounded by
the full physical graph energy, with coefficient one. Actual half-open
period cells are injective; closed-cell energy is used only by monotonicity.
The actual deck saturation and exterior-zero density are proved suppliers. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open ConvexDomain PrimitiveFermiPeriodic

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

theorem actualGlobalStarTrial_energy_budget (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (hwidth : ∀ c, R c + 1 < Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (a : Components Gamma F → ℂ) (Gx Gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a)) Gx Gy) :
    gradientEnergy Gamma Gx Gy ≤ ∑ c : F,
      ENNReal.ofReal (conductance (Classes.length Gamma c.val) (R c) *
        ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) := by
  classical
  let S (c : F) := (actualPrimitiveFermiChart Gamma c.val).symm ''
    (Ioo (-R c - 1) (R c + 1) ×ˢ Ico (0 : ℝ) 1)
  let D := OrbitSurface.projection Gamma ⁻¹' actualStarTrialExterior Gamma F R
  let rho := fun z : ℍ => ENNReal.ofReal
    (z.im ^ 2 * (‖Gx (z.re, z.im)‖ ^ 2 + ‖Gy (z.re, z.im)‖ ^ 2))
  have hS (c : F) : MeasurableSet (S c) :=
    (actualPrimitiveFermiChart Gamma c.val).symm.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Ioo.prod measurableSet_Ico)
  have hD : MeasurableSet D := ((actualStarTrialExterior_open Gamma F R).preimage
    (OrbitSurface.continuous_projection Gamma)).measurableSet
  have hinj (c : F) : InjOn (OrbitSurface.projection Gamma) (S c) :=
    (actual_primitive_closed_cell_projection_inj Gamma c.val (hs c.val c.property)
      (-R c - 1) (R c + 1) (fun r hr =>
        (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩).trans_lt (hwidth c))).mono
          (image_mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hcover : (univ : Set ℍ) ⊆ D ∪ ⋃ c : F,
      OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' S c) := by
    intro z _
    have hpcover : (z.re, z.im) ∈ ⋃ i, actualStarTrialOpenPatch Gamma F R i :=
      actualStarTrialOpenPatch_cover Gamma F R hR z.im_pos
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpcover
    cases i with
    | inl v =>
      obtain ⟨_, hzi⟩ := hi
      have hmem : z ∈ OrbitSurface.projection Gamma ⁻¹'
          (componentImage Gamma F v ∩ actualStarTrialExterior Gamma F R) := interior_subset hzi
      exact Or.inl hmem.2
    | inr cg =>
      rcases cg with ⟨c, gamma⟩
      let Y : ℍ := gamma⁻¹ • z
      have hY : (Y.re, Y.im) ∈ actualStarTrialCollarPatch Gamma F R c := by
        have h0 := hi.2
        change moebiusPlane (gamma : SL(2, ℝ))⁻¹ (z.re, z.im) ∈
          actualStarTrialCollarPatch Gamma F R c at h0
        rw [moebiusPlane_actual] at h0
        simpa only [Y, Subgroup.smul_def, Subgroup.coe_inv] using h0
      have hY0 : (Y.re, Y.im) ∈ framedOpenSet (actualCutLiftFrame Gamma c.val 1)
          (physicalFermiStrip (Classes.length Gamma c.val) (-R c - 1) (R c + 1)) := by
        simpa only [actualCutLiftFrame, Subgroup.coe_one, one_mul,
          actualStarTrialCollarPatch, classAxisFrame] using hY
      obtain ⟨p, hp, he⟩ := actual_lift_point_of_framed_strip Gamma c.val 1
        (-R c - 1) (R c + 1) Y hY0
      have he0 : (actualPrimitiveFermiChart Gamma c.val).symm p = Y := by
        simpa only [actualCutLiftFermiChart_symm, Subgroup.coe_one, one_smul] using he
      have himage : OrbitSurface.projection Gamma Y ∈ OrbitSurface.projection Gamma ''
          ((actualPrimitiveFermiChart Gamma c.val).symm ''
            (Ioo (-R c - 1) (R c + 1) ×ˢ (univ : Set ℝ))) :=
        ⟨Y, ⟨p, ⟨hp, mem_univ _⟩, he0⟩, rfl⟩
      rw [actual_primitive_fermi_period_cell_saturation] at himage
      right
      apply mem_iUnion_of_mem c
      change OrbitSurface.projection Gamma z ∈ OrbitSurface.projection Gamma '' S c
      have hproj : OrbitSurface.projection Gamma Y = OrbitSurface.projection Gamma z :=
        OrbitSurface.projection_smul Gamma gamma⁻¹ z
      exact hproj ▸ himage
  have hbudget := finite_saturated_FD_energy_cover Gamma univ D MeasurableSet.univ hD
    S hS hinj hcover rho (actual_whole_weak_density_aemeasurable Gamma _ Gx Gy hw)
    (actual_whole_weak_density_deck_invariant Gamma _ Gx Gy hw)
  have hzero := actualGlobalStarTrial_exterior_energy_zero Gamma F hs hd hf R hR a Gx Gy hw
  change (∫⁻ z in OrbitSurface.fundamentalDomain Gamma ∩ D, rho z) = 0 at hzero
  simp only [inter_univ, hzero, zero_add] at hbudget
  have hcell (c : F) : (∫⁻ z in S c, rho z) ≤
      ENNReal.ofReal (conductance (Classes.length Gamma c.val) (R c) *
        ‖a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) -
          a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)‖ ^ 2) := by
    have hsub : S c ⊆ actualStarTrialEnergyCell Gamma F R c :=
      image_mono (prod_mono Subset.rfl Ico_subset_Icc_self)
    have hm : (∫⁻ z in S c, rho z) ≤
        actualWeakPieceEnergy (actualStarTrialEnergyCell Gamma F R c) Gx Gy :=
      lintegral_mono_set hsub
    exact hm.trans (actualGlobalStarTrial_cell_energy Gamma F hs hd R hR
      (fun c => (hwidth c).le) a Gx Gy hw c).le
  exact hbudget.trans (by simpa only [tsum_fintype] using ENNReal.tsum_le_tsum hcell)

end WP.V5.Stage1.FermiCollar
