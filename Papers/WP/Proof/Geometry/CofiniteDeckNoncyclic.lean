import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndParabolic
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndHyperbolic
import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.ParabolicPowerFrame
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength
import Papers.WP.Proof.Geometry.CoherentSL.Chosen
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.CyclicMetric
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet

private theorem area_univ_top_of_bot (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hΓ : Γ = ⊥) :
    OrbitSurface.area Γ univ = ⊤ := by
  let T := nearBoundaryRectangle 0 1 1
  have hT : MeasurableSet T :=
    (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
      (isOpen_lt UpperHalfPlane.continuous_im continuous_const).measurableSet
  have hInj : Function.Injective (OrbitSurface.projection Γ) := by
    intro z w hw
    obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hw
    have ha : (g : SL(2, ℝ)) ∈ (⊥ : Subgroup SL(2, ℝ)) := hΓ ▸ g.property
    have he : (g : SL(2, ℝ)) = 1 := Subgroup.mem_bot.mp ha
    change (g : SL(2, ℝ)) • z = w at hg
    simpa only [he, one_smul] using hg
  have hVol : volume T = ⊤ := volume_nearBoundaryRectangle 0 1 1 (by norm_num) (by norm_num)
  have h := measure_mono (μ := OrbitSurface.area Γ)
    (subset_univ (OrbitSurface.projection Γ '' T))
  rw [OrbitSurface.area_image Γ hT hInj.injOn, hVol] at h
  exact top_le_iff.mp h

/-- A cyclic effective deck group has infinite total area on its actual
complete quotient, including the trivial, parabolic and hyperbolic cases. -/
theorem area_univ_top_of_cyclic (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hΓ : IsCyclic Γ) :
    OrbitSurface.area Γ univ = ⊤ := by
  obtain ⟨g, hg⟩ := Γ.isCyclic_iff_exists_zpowers_eq_top.mp hΓ
  by_cases h1 : g = 1
  · subst g
    exact area_univ_top_of_bot Γ (hg.symm.trans Subgroup.zpowers_one_eq_bot)
  subst Γ
  let a : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  by_cases ht : 2 < |Matrix.trace g.val|
  · apply hyperbolic_cyclic_coordinate_area_top g ht univ MeasurableSet.univ Real.volume_univ
    rw [Set.image_univ_of_surjective (quotientHomeomorph g ht).surjective]
    exact subset_univ _
  · have ha : a ≠ 1 := fun h => h1 (congrArg Subtype.val h)
    have htrace : |Matrix.trace g.val| = 2 :=
      le_antisymm (le_of_not_gt ht) (FreeLoops.abs_trace_ge_two (Subgroup.zpowers g) a)
    obtain ⟨P, δ, q, m, hq, hm, hform, _, _, _, hroot, _⟩ :=
      exists_actual_parabolic_cusp_frame (Subgroup.zpowers g) a ha htrace
    have hmq : (m : ℝ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') hq
    have hpower : (δ : SL(2, ℝ)) ^ m = g := congrArg Subtype.val hroot.symm
    have hframe : inFrame P g = unipotent ((m : ℝ) * q) ∨
        inFrame P g = -unipotent ((m : ℝ) * q) := by
      have h := signed_inFrame_zpow_in_cusp_frame P (δ : SL(2, ℝ)) q hq hform (m : ℤ)
      simpa only [Int.cast_natCast, zpow_natCast, hpower] using h
    exact parabolic_cyclic_area_univ_eq_top P g _ hmq hframe

end WP.V5.Stage1.CyclicMetric

namespace WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel WP.V5.Stage1

/-- The original complete finite-area projective deck group is noncyclic.
This uses the same coherent real lift and physical quotient area. -/
theorem deck_not_isCyclic_of_finite_area (Γ : SurfaceGroup) (harea : area Γ univ ≠ ⊤) :
    ¬ IsCyclic (Deck Γ) := by
  intro hcyc
  let l := CoherentLift.surfaceLift Γ
  let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
  have hvol := (NativeQuotient.liftForward_measurePreserving Γ l).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at hvol
  exact harea (hvol.symm.trans (CyclicMetric.area_univ_top_of_cyclic l.group
    (l.equivalence.isCyclic.mpr hcyc)))

end WP.V5.Local.Representation
