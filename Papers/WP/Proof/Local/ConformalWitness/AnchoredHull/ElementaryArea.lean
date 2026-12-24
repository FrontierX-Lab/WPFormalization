import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.TrivialComponent
import Papers.WP.Proof.Geometry.ActualCuspCalibration.BoundaryUnfolding
import Papers.WP.Proof.Geometry.ActualCuspCalibration.WeightedExhaustion
import Papers.WP.Proof.Geometry.ActualCuspCoordinate.Frame
import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer
import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.CompactCuts

/-! Elementary branches of the Appendix X anchored isoperimetric bound.
The original regions use their own complete plane or parabolic quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.PlaneArea WP.V5.Stage1.HyperbolicH1
open WP.V5.Stage1.CuspCalibration WP.V5.Stage1.CuspPartitionArea WP.V5.Stage1.CuspCoordinate

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The exact elementary plane estimate on the region's original
quotient. Local Euclidean frontier finiteness follows from the
original hyperbolic frontier hypothesis inside compact chart windows. -/
theorem actual_hyperbolic_plane_area_le_frontier (hΓ : Γ = ⊥)
    (A : Set (OrbitSurface Γ)) (hA : MeasurableSet A)
    (hfin : OrbitSurface.area Γ A ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' A) ∩ K) < ⊤) :
    OrbitSurface.area Γ A ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier A) := by
  let W := OrbitSurface.projection Γ ⁻¹' A
  have hW : MeasurableSet W := hA.preimage (OrbitSurface.measurable_projection Γ)
  obtain ⟨hArea, hFront⟩ := trivial_quotient_area_frontier Γ hΓ W hW
  have he : OrbitSurface.projection Γ '' W = A :=
    image_preimage_eq _ (OrbitSurface.projection_surjective Γ)
  rw [he] at hArea hFront
  rw [hArea, hFront]
  apply finite_area_plane_set_le_frontier_hausdorff_one W hW (hArea ▸ hfin)
  intro T hT hTpos
  have hrange : T ⊆ range UpperHalfPlane.coe := fun w hw => ⟨⟨w, hTpos hw⟩, rfl⟩
  have hpre : IsCompact (UpperHalfPlane.coe ⁻¹' T) :=
    UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr (by
      rw [image_preimage_eq_inter_range, inter_eq_self_of_subset_left hrange]
      exact hT)
  rw [coordinate_frontier_inter_positive_compact W T hrange]
  exact (coordinateH1_compact_lt_top (frontier W) _ hpre (hLocal _ hpre)).ne

private theorem signed_unit_parabolic_area_le_frontier
    (g P : SL(2, ℝ)) (hΓ : Γ = Subgroup.zpowers g)
    (e : ℝ) (he : e = 1 ∨ e = -1)
    (hFrame : inFrame P g = unipotent e ∨ inFrame P g = -unipotent e)
    (A : Set (OrbitSurface Γ)) (hA : MeasurableSet A)
    (hfin : OrbitSurface.area Γ A ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' A) ∩ K) < ⊤) :
    OrbitSurface.area Γ A ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier A) := by
  subst Γ
  let H := Subgroup.zpowers g
  let W := OrbitSurface.projection H ⁻¹' A
  have hW : MeasurableSet W := hA.preimage (OrbitSurface.measurable_projection H)
  have hArea : (∫⁻ z in W, cuspWeight P z) = OrbitSurface.area H A :=
    actual_unit_width_cusp_region_area P g e he hFrame A hA
  have hBound := actual_unit_width_cusp_boundary_unfold P g e he hFrame
    (frontier A) isClosed_frontier.measurableSet
  have hFront : OrbitSurface.projection H ⁻¹' frontier A = frontier W :=
    (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap.preimage_frontier_eq_frontier_preimage
      (OrbitSurface.continuous_projection H) A
  rw [hFront] at hBound
  have hLimit := cusp_periodic_divergence_tendsto_weighted_area P W (hArea.symm ▸ hfin)
  rw [hArea] at hLimit
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLimit.abs
  rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin] at h
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro n
  rw [← hBound]
  exact framed_periodic_divergence_le_boundary P W hW hLocal (n + 1 : ℝ) (by positivity)

/-- The full parabolic cylinder has the same constant-one bound. Its
period-one frame is constructed from the genuine nontrivial cyclic
generator. The whole original frontier, including the finite end, is used. -/
theorem actual_parabolic_cylinder_area_le_frontier
    (g : SL(2, ℝ)) (hΓ : Γ = Subgroup.zpowers g) (hg : g ≠ 1)
    (hPar : |Matrix.trace g.val| = 2)
    (A : Set (OrbitSurface Γ)) (hA : MeasurableSet A)
    (hfin : OrbitSurface.area Γ A ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' A) ∩ K) < ⊤) :
    OrbitSurface.area Γ A ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier A) := by
  let a : Γ := ⟨g, hΓ.symm ▸ Subgroup.mem_zpowers g⟩
  have ha : a ≠ 1 := fun he => hg (congrArg Subtype.val he)
  obtain ⟨P, δ, q, m, hq, _, hForm, _, _, _, hRoot, _⟩ :=
    exists_actual_parabolic_cusp_frame Γ a ha hPar
  have hGen : Γ = Subgroup.zpowers (δ : SL(2, ℝ)) := by
    apply le_antisymm
    · calc
        Γ = Subgroup.zpowers g := hΓ
        _ ≤ Subgroup.zpowers (δ : SL(2, ℝ)) := Subgroup.zpowers_le.mpr
          (Subgroup.mem_zpowers_iff.mpr ⟨m, by
            rw [zpow_natCast]
            exact (congrArg Subtype.val hRoot).symm⟩)
    · exact Subgroup.zpowers_le.mpr δ.property
  let y := Real.log |q|
  let D := diagonal y
  let e := q / |q|
  have he : e = 1 ∨ e = -1 := by
    rcases lt_or_gt_of_ne hq with h | h
    · right
      change q / |q| = -1
      rw [abs_of_neg h, div_neg, div_self hq]
    · left
      change q / |q| = 1
      rw [abs_of_pos h, div_self hq]
  have hScale : (Real.exp (y / 2))⁻¹ ^ 2 * q = e := by
    rw [inv_pow, pow_two, ← Real.exp_add, add_halves]
    dsimp only [y, e]
    rw [Real.exp_log (abs_pos.mpr hq), div_eq_mul_inv, mul_comm]
  have hConj : inFrame (P * D) (δ : SL(2, ℝ)) =
      D⁻¹ * inFrame P (δ : SL(2, ℝ)) * D := by unfold inFrame; group
  have hD : D⁻¹ * unipotent q * D = unipotent e :=
    (diagonal_inverse_conjugate_unipotent y q).trans (congrArg unipotent hScale)
  have hFrame : inFrame (P * D) (δ : SL(2, ℝ)) = unipotent e ∨
      inFrame (P * D) (δ : SL(2, ℝ)) = -unipotent e := by
    rw [hConj]
    rcases hForm with h | h
    · exact Or.inl (by rw [h, hD])
    · exact Or.inr (by rw [h, mul_neg, neg_mul, hD])
  exact signed_unit_parabolic_area_le_frontier Γ δ (P * D) hGen e he hFrame A hA hfin hLocal

end WP.V5.Local.ConformalWitness.AnchoredHull
