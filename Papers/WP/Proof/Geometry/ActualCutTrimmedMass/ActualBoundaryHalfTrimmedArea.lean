import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryMetricTube
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryLiftClassIdentity
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualNearCutLiftBoundary
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualFiniteTrimmedArea
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualClosedCutArea
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualCallerCellL2
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualNativeCallerOpenCover
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualCallerRadialSign
import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualNativeCollarsDisjoint

/-! The strict trimmed collar has exactly one inward half-cell for each
physical boundary component of the original closed cut quotient. -/

noncomputable section

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open Axial Axial.Classification WP.Geometry.HyperbolicCollar

private theorem actual_removed_point_in_native_trimmed_tube (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (c : Classes.Primitive Gamma) (hc : c ∈ F)
    (b : ℝ) (hb : Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (x : ℍ) (hx : x ∈ pieceDomain Gamma F z)
    (hm : infDist (OrbitSurface.projection Gamma x) (Classes.trace Gamma c) <
      physicalTrimmingRadius (Classes.length Gamma c) b) :
    ∃ k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)),
      finiteCutBoundaryPeriod Gamma F hs hd z hz k = Classes.length Gamma c ∧
      let i := boundaryComponentLift Gamma F hs hd z hz k
      let R := physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b
      OrbitSurface.projection (pieceGroup Gamma F z) x ∈
        OrbitSurface.projection (pieceGroup Gamma F z) ''
          ((actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm ''
            {p : Plane | |p.1| < R}) := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  let R := physicalTrimmingRadius (Classes.length Gamma c) b
  change OrbitSurface.projection Gamma x ∈ {p | infDist p
    (OrbitSurface.projection Gamma '' range u.axis) < R} at hm
  rw [← projection_image_metric_tube Gamma (range u.axis) (range_nonempty _) (R)] at hm
  obtain ⟨y, hy, he⟩ := hm
  obtain ⟨delta, hdelt⟩ := (OrbitSurface.projection_eq_iff Gamma y x).mp he
  let e := actualCutLiftFermiChart Gamma c delta
  have hrad : |(e x).1| < R := by
    have hy' : infDist y (range (hyperbolicAxis gamma hgamma)) < R := by
      rwa [← representedAxis_range_eq Gamma u gamma hgamma hdeck]
    rw [actual_upstairs_distance_Fermi] at hy'
    rw [← hdelt, actualCutLiftFermiChart_apply]
    change |(axialFermiChart gamma hgamma
      ((delta : SL(2, ℝ))⁻¹ • ((delta : SL(2, ℝ)) • y))).1| < R
    simpa only [inv_smul_smul] using hy'
  let i : BoundaryCutLift Gamma F z := ⟨(⟨c, hc⟩, delta),
    actual_near_cut_lift_is_boundary Gamma F hs hd z hz c hc delta b hb hsmall x hx (by linarith only [hrad])⟩
  let k := boundaryCutLiftComponent Gamma F z i
  let j := boundaryComponentLift Gamma F hs hd z hz k
  have hcj : j.val.1.val = c := actual_boundary_lift_class_eq_chosen Gamma F hs hd z hz i
  have hperiod : finiteCutBoundaryPeriod Gamma F hs hd z hz k = Classes.length Gamma c :=
    congrArg (Classes.length Gamma) hcj
  refine ⟨k, hperiod, ?_⟩
  change OrbitSurface.projection (pieceGroup Gamma F z) x ∈
    OrbitSurface.projection (pieceGroup Gamma F z) ''
      ((actualCutLiftFermiChart Gamma j.val.1.val j.val.2).symm ''
        {p : Plane | |p.1| < physicalTrimmingRadius
          (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b})
  rw [hperiod, ← actual_boundary_lift_tube_eq_chosen Gamma F hs hd z hz i (R)]
  exact ⟨x, ⟨e x, hrad, e.symm_apply_apply x⟩, rfl⟩


private theorem physical_open_positive_half_cell_area (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R) :
    physicalFermiArea ell (Ico 0 R ×ˢ Ico (0 : ℝ) 1) = ENNReal.ofReal (ell * Real.sinh R) := by
  unfold physicalFermiArea
  rw [withDensity_apply _ (measurableSet_Ico.prod measurableSet_Ico)]
  change (∫⁻ p in Ico (0 : ℝ) R ×ˢ Ico (0 : ℝ) 1,
    ENNReal.ofReal (ell * Real.cosh p.1) ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one, mul_one]
  have hint : IntegrableOn (fun r : ℝ => ell * Real.cosh r) (Ico 0 R) :=
    (continuous_const.mul Real.continuous_cosh).integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun r => mul_nonneg hell.le (Real.cosh_pos r).le))]
  apply congrArg ENNReal.ofReal
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_const_mul]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := R) (fun r _ => Real.hasDerivAt_sinh r)
    (Real.continuous_cosh.intervalIntegrable 0 R)
  rw [hFTC, Real.sinh_zero, sub_zero]

private theorem physical_open_negative_half_cell_area (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R) :
    physicalFermiArea ell (Ioc (-R) 0 ×ˢ Ico (0 : ℝ) 1) = ENNReal.ofReal (ell * Real.sinh R) := by
  unfold physicalFermiArea
  rw [withDensity_apply _ (measurableSet_Ioc.prod measurableSet_Ico)]
  change (∫⁻ p in Ioc (-R) (0 : ℝ) ×ˢ Ico (0 : ℝ) 1,
    ENNReal.ofReal (ell * Real.cosh p.1) ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one, mul_one]
  have hint : IntegrableOn (fun r : ℝ => ell * Real.cosh r) (Ioc (-R) 0) :=
    (continuous_const.mul Real.continuous_cosh).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun r => mul_nonneg hell.le (Real.cosh_pos r).le))]
  apply congrArg ENNReal.ofReal
  rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr hR), intervalIntegral.integral_const_mul]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -R) (b := (0 : ℝ)) (fun r _ => Real.hasDerivAt_sinh r)
    (Real.continuous_cosh.intervalIntegrable (-R) 0)
  rw [hFTC, Real.sinh_zero, Real.sinh_neg, zero_sub, neg_neg]


variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "K" => ConnectedComponents (boundary Γ C)
local notation "i" k:max => boundaryComponentLift Δ F hs hd z hz k
set_option quotPrecheck false in
local notation "e" k:max => actualCutLiftFermiChart Δ (i k).val.1.val (i k).val.2
local notation "ell" k:max => finiteCutBoundaryPeriod Δ F hs hd z hz k

/-- Exactly the physical removed subset of the original cut piece is covered
by its native narrow tubes, with the original width and all physical sides. -/
theorem actual_piece_removed_eq_native_narrow_tubes (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Δ c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    imageDomain Γ C ∩ ambientMap Δ F z ⁻¹' actualRemovedCollars Δ F b =
      ⋃ k : K, imageDomain Γ C ∩ OrbitSurface.projection Γ ''
        ((e k).symm '' {p : Plane | |p.1| < physicalTrimmingRadius (ell k) b}) := by
  ext q
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hrem⟩
    change ambientMap Δ F z (OrbitSurface.projection Γ x) ∈ actualRemovedCollars Δ F b at hrem
    rw [ambientMap_project] at hrem
    obtain ⟨c, hrem⟩ := mem_iUnion.mp hrem
    obtain ⟨hc, hrem⟩ := mem_iUnion.mp hrem
    obtain ⟨k, _, hTube⟩ := actual_removed_point_in_native_trimmed_tube
      Δ F hs hd z hz c hc b (hb c hc) hsmall x hx hrem
    exact mem_iUnion.mpr ⟨k, ⟨⟨x, hx, rfl⟩, hTube⟩⟩
  · intro h
    obtain ⟨k, hq, x, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.mp h
    refine ⟨hq, ?_⟩
    let c := (i k).val.1.val
    have hc : c ∈ F := (i k).val.1.property
    have hperiod : ell k = Classes.length Δ c := rfl
    change ambientMap Δ F z (OrbitSurface.projection Γ ((e k).symm p)) ∈
      actualRemovedCollars Δ F b
    rw [ambientMap_project]
    refine mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, ?_⟩⟩
    change OrbitSurface.projection Δ ((e k).symm p) ∈
      {y | infDist y (Classes.trace Δ c) < physicalTrimmingRadius (Classes.length Δ c) b}
    have hS : (axisLift Δ c (i k).val.2).Nonempty :=
      ⟨((i k).val.2 : SL(2, ℝ)) • (Classes.representative Δ c).axis 0,
        ⟨_, mem_range_self 0, rfl⟩⟩
    rw [← projection_axisLift Δ c (i k).val.2,
      ← projection_image_metric_tube Δ _ hS (physicalTrimmingRadius (Classes.length Δ c) b)]
    refine mem_image_of_mem _ ?_
    change infDist ((e k).symm p) (axisLift Δ c (i k).val.2) <
      physicalTrimmingRadius (Classes.length Δ c) b
    rw [actual_lift_distance_Fermi, (e k).apply_symm_apply]
    exact hperiod ▸ hp

include hs hd hz in
private theorem native_narrow_tube_eq_half_cell_of_radial
    (k : K) (R : ℝ) (J : Set ℝ)
    (hInside : (e k).symm '' (J ×ˢ (univ : Set ℝ)) ⊆ C)
    (hWide : ∀ r ∈ J, |r| < R)
    (hRadial : ∀ p : Plane, |p.1| < R → (e k).symm p ∈ C → p.1 ∈ J) :
    imageDomain Γ C ∩ OrbitSurface.projection Γ '' ((e k).symm '' {p : Plane | |p.1| < R}) =
      OrbitSurface.projection Γ '' ((e k).symm '' (J ×ˢ Ico (0 : ℝ) 1)) := by
  ext y
  constructor
  · rintro ⟨⟨w, hw, hwy⟩, x, ⟨p, hp, rfl⟩, hpy⟩
    obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ w ((e k).symm p)).mp
      (hwy.trans hpy.symm)
    have hmem : (e k).symm p ∈ C := hg ▸ pieceDomain_invariant Δ F z g w hw
    have hpJ : p.1 ∈ J := hRadial p hp hmem
    have hnorm := actual_caller_projection_normalize_angle Δ F hs hd z hz
      (i k).val.1.val (i k).val.1.property (i k).val.2 (i k).property p
    exact ⟨_, ⟨(p.1, Int.fract p.2), ⟨hpJ, Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩,
      hnorm.trans hpy⟩
  · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨⟨_, hInside ⟨p, ⟨hp.1, mem_univ _⟩, rfl⟩, rfl⟩,
      ⟨_, ⟨p, hWide p.1 hp.1, rfl⟩, rfl⟩⟩

/-- The intersected tube at a physical boundary component is the image of
its signed inward half-cell with one angular period. -/
theorem actual_boundary_narrow_tube_eq_inward_half
    (k : K) (R : ℝ) (hR : 0 < R)
    (hwidth : R ≤ Real.arsinh (1 / Real.sinh (ell k / 2))) :
    let T := imageDomain Γ C ∩ OrbitSurface.projection Γ '' ((e k).symm '' {p : Plane | |p.1| < R})
    T = OrbitSurface.projection Γ '' ((e k).symm '' (Ico 0 R ×ˢ Ico (0 : ℝ) 1)) ∨
      T = OrbitSurface.projection Γ '' ((e k).symm '' (Ioc (-R) 0 ×ˢ Ico (0 : ℝ) 1)) := by
  let c := (i k).val.1.val
  let d := (i k).val.2
  have hc : c ∈ F := (i k).val.1.property
  obtain ⟨hp, hpc⟩ | ⟨hn, hnc⟩ :=
    actual_lift_boundary_inward_half Δ F hs hd c hc d z (i k).property R hR hwidth
  · left
    apply native_narrow_tube_eq_half_cell_of_radial Δ F hs hd z hz k R (Ico 0 R)
    · exact subset_trans (image_mono (prod_mono Ico_subset_Icc_self Subset.rfl)) hpc
    · intro r hr
      rw [abs_of_nonneg hr.1]
      exact hr.2
    · intro p hpR hpC
      have hpos : 0 < ((e k) ((e k).symm (R / 2, 0))).1 := by
        rw [(e k).apply_symm_apply]
        exact half_pos hR
      have hsign := actual_closed_caller_radial_nonneg Δ F z c hc d _ hp hpos _ hpC
      change 0 ≤ ((e k) ((e k).symm p)).1 at hsign
      rw [(e k).apply_symm_apply] at hsign
      exact ⟨hsign, (le_abs_self p.1).trans_lt hpR⟩
  · right
    apply native_narrow_tube_eq_half_cell_of_radial Δ F hs hd z hz k R (Ioc (-R) 0)
    · exact subset_trans (image_mono (prod_mono Ioc_subset_Icc_self Subset.rfl)) hnc
    · intro r hr
      rw [abs_of_nonpos hr.2]
      linarith [hr.1]
    · intro p hpR hpC
      have hneg : ((e k) ((e k).symm (-R / 2, 0))).1 < 0 := by
        rw [(e k).apply_symm_apply]
        change -R / 2 < 0
        linarith
      have hsign := actual_closed_caller_radial_nonpos Δ F z c hc d _ hn hneg _ hpC
      change ((e k) ((e k).symm p)).1 ≤ 0 at hsign
      rw [(e k).apply_symm_apply] at hsign
      exact ⟨(abs_lt.mp hpR).1, hsign⟩

include hs hd hz in
private theorem native_half_cell_area
    (k : K) (lo hi : ℝ) (J : Set ℝ) (hmeas : MeasurableSet J) (hJ : J ⊆ Icc lo hi)
    (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (ell k / 2))) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' ((e k).symm '' (J ×ˢ Ico (0 : ℝ) 1))) =
      physicalFermiArea (ell k) (J ×ˢ Ico (0 : ℝ) 1) := by
  rw [OrbitSurface.area_image Γ
    ((e k).symm.measurableEmbedding.measurableSet_image.mpr (hmeas.prod measurableSet_Ico))
    ((actual_child_lift_closed_cell_projection_inj Δ F z (i k).val.1.val (i k).val.2
      (hs _ (i k).val.1.property) lo hi hwidth).mono (image_mono (prod_mono hJ Subset.rfl)))]
  have hm := (actualCutLiftFermiChart_symm_measurePreserving Δ (i k).val.1.val (i k).val.2)
    |>.measure_preimage_emb (e k).symm.measurableEmbedding ((e k).symm '' (J ×ˢ Ico (0 : ℝ) 1))
  rw [preimage_image_eq _ (e k).symm.injective] at hm
  exact hm.symm

/-- The area of the inward part of the narrow native tube is exactly the
width-dependent physical area of one half-collar. -/
theorem actual_boundary_removed_half_area (k : K) (b : ℝ) (hb : ell k < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    OrbitSurface.area Γ (imageDomain Γ C ∩ OrbitSurface.projection Γ ''
      ((e k).symm '' {p : Plane | |p.1| < physicalTrimmingRadius (ell k) b})) =
      ENNReal.ofReal (Real.sqrt (b ^ 2 - (ell k) ^ 2)) := by
  let R := physicalTrimmingRadius (ell k) b
  have hell := finiteCutBoundaryPeriod_pos Δ F hs hd z hz k
  have hR : 0 < R := physicalTrimmingRadius_pos (ell k) b hell hb
  have hw : R < Real.arsinh (1 / Real.sinh (ell k / 2)) :=
    (lt_add_of_pos_right R zero_lt_one).trans
      (physical_trimming_outer_unit_lt_standard (ell k) b hell hb hsmall)
  rw [← physical_trimmed_half_area_eq _ _ hell hb.le]
  obtain h | h := actual_boundary_narrow_tube_eq_inward_half Δ F hs hd z hz k R hR hw.le
  · rw [h, native_half_cell_area Δ F hs hd z hz k 0 R (Ico 0 R)
      measurableSet_Ico Ico_subset_Icc_self]
    · exact physical_open_positive_half_cell_area _ _ hell hR.le
    · intro r hr
      rw [abs_of_nonneg hr.1]
      exact hr.2.trans_lt hw
  · rw [h, native_half_cell_area Δ F hs hd z hz k (-R) 0 (Ioc (-R) 0)
      measurableSet_Ioc Ioc_subset_Icc_self]
    · exact physical_open_negative_half_cell_area _ _ hell hR.le
    · intro r hr
      rw [abs_of_nonpos hr.2]
      exact (show -r ≤ R by linarith [hr.1]).trans_lt hw

/-- The exact removed area in the original closed cut quotient, summed
over physical boundary components with their own original lengths. -/
theorem actual_piece_removed_area_eq_boundary_half_sum (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Δ c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    canonicalArea Γ C ((closedPieceAmbientMap Δ F z) ⁻¹' actualRemovedCollars Δ F b) =
      ∑' k : K, ENNReal.ofReal (Real.sqrt (b ^ 2 - (ell k) ^ 2)) := by
  let T (k : K) := imageDomain Γ C ∩ OrbitSurface.projection Γ ''
    ((e k).symm '' {p : Plane | |p.1| < physicalTrimmingRadius (ell k) b})
  have hT : (Subtype.val : Space Γ C → OrbitSurface Γ) ''
      ((closedPieceAmbientMap Δ F z) ⁻¹' actualRemovedCollars Δ F b) = ⋃ k : K, T k := by
    rw [← actual_piece_removed_eq_native_narrow_tubes Δ F hs hd z hz b hb hsmall]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.property, hp⟩
    · rintro ⟨hq, hp⟩
      exact ⟨⟨q, hq⟩, hp, rfl⟩
  have hmeas (k : K) : MeasurableSet (T k) :=
    (imageDomain_closed Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z))
      |>.measurableSet.inter (actual_native_tube_image_isOpen Δ F z
        (i k).val.1.val (i k).val.2 (physicalTrimmingRadius (ell k) b)).measurableSet
  have hlen (k : K) : ell k < b := hb _ (i k).val.1.property
  have hsub (k : K) : T k ⊆ OrbitSurface.projection Γ ''
      ((e k).symm '' {p : Plane | |p.1| < Real.arsinh (1 / Real.sinh (ell k / 2))}) := by
    have h := physical_trimming_outer_unit_lt_standard (ell k) b
      (finiteCutBoundaryPeriod_pos Δ F hs hd z hz k) (hlen k) hsmall
    exact inter_subset_right.trans (image_mono (image_mono
      (fun p hp => (show |p.1| < physicalTrimmingRadius (ell k) b from hp).trans
        ((lt_add_of_pos_right _ zero_lt_one).trans h))))
  have hdisj : Pairwise (fun k l => Disjoint (T k) (T l)) :=
    fun k l hkl => (actual_all_native_standard_collar_images_pairwise Δ F hs hd z hz hkl)
      |>.mono (hsub k) (hsub l)
  letI := finite_cut_boundary_components Δ F hs hd z hz
  rw [canonicalArea_apply Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z), hT,
    measure_iUnion hdisj hmeas]
  exact tsum_congr fun k => actual_boundary_removed_half_area Δ F hs hd z hz k b (hlen k) hsmall

end WP.V5.Stage1.FermiCollar
