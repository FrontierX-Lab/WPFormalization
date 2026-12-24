import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspArea
import Papers.WP.Proof.Geometry.HyperbolicParabolicDeformation
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFiniteStrips
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAlgebra
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeamLength

/-! Truncating the interface of an actual relative cut at deep horocycles in M.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicModel.Axial AxisClassification ParabolicDeformation
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

private theorem cuspClassFrontier_length_le (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (c : ParabolicCuspClass Γ)
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4) :
    (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
      (frontier (cuspClassRegionAt Γ e c)) ≤ ENNReal.ofReal (2 * Real.sinh e) := by
  let γ := (cuspClassPrimitive Γ c).val
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  let a := cuspCutHeight q e
  let hq : q ≠ 0 := cuspClassShift_ne_zero Γ c
  let horo := actualHorocycle Γ γ P q (cuspClassFrame_form Γ c) e
  let p (t : ℝ) := OrbitSurface.projection Γ (P • horizontal q (Real.exp a) (Real.exp_pos a) t)
  have hp (t : ℝ) : p t = horo ((t * q : ℝ) : AddCircle q) := by
    rw [show p t = actualAmbientCuspMap Γ P a (0, t * q) by
      simp [p, actualAmbientCuspMap, ambientCuspUpper, horizontal]]
    simpa only [Prod.fst, Prod.snd, sub_zero, horo, actualHorocycle, actualCylinderInclusion,
      ContinuousMap.coe_mk, a] using
      actualAmbientCuspMap_eq_cylinder Γ γ P q (cuspClassFrame_form Γ c) a (0, t * q)
  have hr : range horo = p '' Ico (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      let E := AddCircle.homeomorphAddCircle (1 : ℝ) q (by norm_num) hq
      let t := AddCircle.equivIco (1 : ℝ) 0 (E.symm u)
      have ht : ((t.val : ℝ) : AddCircle (1 : ℝ)) = E.symm u := AddCircle.coe_equivIco
      refine ⟨t.val, by simpa only [zero_add] using t.property, ?_⟩
      have hu := congrArg E ht
      simp only [E, AddCircle.homeomorphAddCircle_apply_mk, inv_one, one_mul,
        Homeomorph.apply_symm_apply] at hu
      rw [hp, hu]
    · rintro ⟨t, _, rfl⟩
      rw [hp]
      exact mem_range_self _
  have hP : Isometry (fun z : ℍ => P • z) := isometry_smul ℍ P
  have hLip : LipschitzWith ⟨|q| / Real.exp a, by positivity⟩ p := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    change dist (p t) (p u) ≤ (|q| / Real.exp a) * dist t u
    exact (OrbitSurface.dist_projection_le Γ _ _).trans
      (by simpa only [hP.dist_eq] using horizontal_dist_le q (Real.exp a) (Real.exp_pos a) t u)
  rw [cuspClassRegionAt_representative,
    frontier_cuspRegion Γ γ (cuspClassPrimitive Γ c).property P q
      (cuspClassFrame_form Γ c) hq e he heq]
  change (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (range horo) ≤ _
  rw [hr]
  have h := hLip.hausdorffMeasure_image_le (by norm_num : 0 ≤ (1 : ℝ)) (Ico (0 : ℝ) 1)
  rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_coe_nnreal] at h
  change _ ≤ ENNReal.ofReal (|q| / Real.exp a) at h
  simpa only [a, signed_cusp_cut_height_normalization q e hq he] using h

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "μ" => canonicalArea Γ C
local notation "ν" => (Measure.hausdorffMeasure 1 : Measure X)
local notation "coreDepth" => finiteCutCoreDepth Δ F z hz
local notation "I" => (Subtype.val ⁻¹' componentOrbitImage Δ F z : Set X)

private theorem smaller_cusp_region_subset (c : ParabolicCuspClass Γ)
    {e : ℝ} (hed : e ≤ coreDepth) : cuspClassRegionAt Γ e c ⊆ cuspClassRegionAt Γ coreDepth c := by
  rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  change dist x _ < 2 * e at hx
  change dist x _ < 2 * coreDepth
  exact hx.trans_le (by linarith)

private theorem relative_thinPart_iff (e : ℝ) (hed : e ≤ coreDepth) (p : X) :
    closedPieceAmbientMap Δ F z p ∈ parabolicThinPart Δ e ↔
      p.val ∈ parabolicThinPart Γ e := by
  obtain ⟨x, hxC, hxp⟩ := p.property
  constructor
  · intro hp
    change ambientMap Δ F z p.val ∈ _ at hp
    rw [← hxp, ambientMap_project] at hp
    obtain ⟨γ, hγ, hxγ⟩ := exists_primitive_small_mover_at_lift Δ e x hp
    have hcore : x ∈ displacementRegion γ coreDepth := by
      change dist x _ < 2 * coreDepth
      exact hxγ.trans_le (by linarith)
    let η := restrictAmbientCoreCusp Δ F z hz ⟨γ, hγ⟩ x hxC hcore
    exact ⟨x, hxp, η.val, η.property.1, η.property.2.1, hxγ⟩
  · rintro ⟨w, hwp, γ, hγ, ht, hw⟩
    let γΔ : Δ := ⟨γ.val, pieceGroup_le Δ F z γ.property⟩
    have hne : γΔ ≠ 1 := fun he =>
      hγ (Subtype.ext (congrArg (fun a : Δ => a.val) he))
    refine ⟨w, ?_, γΔ, hne, ht, hw⟩
    change OrbitSurface.projection Δ w = ambientMap Δ F z p.val
    rw [← hwp, ambientMap_project]

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ b ∈ F, c ≠ b → Disjoint (Classes.trace Δ c) (Classes.trace Δ b))

include hf hs hd

/-- Truncating all actual cusp tails at the same smaller displacement depth
produces a relatively open side with compact closure. The original Hausdorff
length and area pay at most one normalized horocycle for each cusp. -/
theorem finiteCut_relative_interface_cusp_truncation {D : Set X} (hD : IsOpen D)
    (e : ℝ) (he : 0 < e) (hed : e ≤ coreDepth) :
    letI : Finite (ParabolicCuspClass Γ) := finite_finiteCutCuspClasses Δ F z hz hf
    letI : Fintype (ParabolicCuspClass Γ) := Fintype.ofFinite _
    let V : ParabolicCuspClass Γ → Set X := fun c => Subtype.val ⁻¹' cuspClassRegionAt Γ e c
    let D' := D \ closure (⋃ c, V c)
    IsOpen D' ∧ IsCompact (closure D') ∧
      ν (frontier D' ∩ I) ≤ ν (frontier D ∩ I) +
        ∑ _c : ParabolicCuspClass Γ, ENNReal.ofReal (2 * Real.sinh e) ∧
      |Measure.real μ D' - Measure.real μ D| ≤ ∑ _c : ParabolicCuspClass Γ, 2 * Real.sinh e := by
  classical
  let : Finite (ParabolicCuspClass Γ) := finite_finiteCutCuspClasses Δ F z hz hf
  let := Fintype.ofFinite (ParabolicCuspClass Γ)
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr
    (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area⟩
  let V : ParabolicCuspClass Γ → Set X := fun c => Subtype.val ⁻¹' cuspClassRegionAt Γ e c
  let U := ⋃ c, V c
  let D' := D \ closure U
  change IsOpen D' ∧ IsCompact (closure D') ∧
    ν (frontier D' ∩ I) ≤ ν (frontier D ∩ I) +
      ∑ c : ParabolicCuspClass Γ, ENNReal.ofReal (2 * Real.sinh e) ∧
    |Measure.real μ D' - Measure.real μ D| ≤ ∑ c : ParabolicCuspClass Γ, 2 * Real.sinh e
  have heq := hed.trans_lt (finiteCutCoreDepth_lt_quarter Δ F z hz)
  have hV (c : ParabolicCuspClass Γ) : IsOpen (V c) :=
    (isOpen_cuspClassRegionAt Γ e c).preimage continuous_subtype_val
  have hsub (c : ParabolicCuspClass Γ) :
      closure (cuspClassRegionAt Γ e c) ⊆ imageDomain Γ C :=
    (closure_mono (smaller_cusp_region_subset Δ F z hz c hed)).trans
      (finiteCut_core_cusp_support Δ F z hz c)
  have hcl (c : ParabolicCuspClass Γ) :
      closure (V c) = Subtype.val ⁻¹' closure (cuspClassRegionAt Γ e c) := by
    have hr : cuspClassRegionAt Γ e c ⊆ range (Subtype.val : X → OrbitSurface Γ) := by
      rw [Subtype.range_coe]
      exact subset_closure.trans (hsub c)
    ext p
    rw [closure_subtype, show V c = Subtype.val ⁻¹' cuspClassRegionAt Γ e c from rfl,
      image_preimage_eq_of_subset hr]
    rfl
  have hlen (c : ParabolicCuspClass Γ) : ν (frontier (V c)) ≤
      ENNReal.ofReal (2 * Real.sinh e) := by
    rw [(hV c).frontier_eq, hcl c, ← preimage_sdiff,
      ← (isOpen_cuspClassRegionAt Γ e c).frontier_eq]
    have hiso : Isometry (Subtype.val : X → OrbitSurface Γ) := fun _ _ => rfl
    rw [hiso.hausdorffMeasure_preimage (Or.inl (by norm_num : 0 ≤ (1 : ℝ))) _]
    exact (measure_mono inter_subset_left).trans (cuspClassFrontier_length_le Γ c e he heq)
  have harea (c : ParabolicCuspClass Γ) : Measure.real μ (closure (V c)) = 2 * Real.sinh e := by
    have hh := finiteCut_area_preimage Δ F z hz hf hs hd _ (hsub c)
    change μ (Subtype.val ⁻¹' closure (cuspClassRegionAt Γ e c)) =
      OrbitSurface.area Γ (closure (cuspClassRegionAt Γ e c)) at hh
    rw [Measure.real, hcl c, hh, area_closure_cuspClassRegionAt Γ e he heq c]
    exact ENNReal.toReal_ofReal (by positivity)
  have hdisj : Pairwise (fun c k => Disjoint (closure (V c)) (closure (V k))) := by
    intro c k hck
    rw [hcl, hcl]
    exact (cuspClassClosedTails_pairwiseDisjoint Γ e he heq hck).preimage _
  have hU : U = Subtype.val ⁻¹' parabolicThinPart Γ e := by
    rw [parabolicThinPart_eq_cuspClassRegions, preimage_iUnion]
  have hK : IsCompact Uᶜ := by
    have heq' : Uᶜ = closedPieceAmbientMap Δ F z ⁻¹' deepParabolicTruncation Δ e := by
      ext p
      rw [hU]
      exact not_congr (relative_thinPart_iff Δ F z hz e hed p).symm
    rw [heq']
    exact closedPieceAmbientMap_compact_preimage Δ F z hz hs hd _
      (isCompact_deepParabolicTruncation Δ hf e he)
  refine ⟨hD.sdiff isClosed_closure, hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ hx h => hx.2 (subset_closure h)) hK.isClosed), ?_, ?_⟩
  · have hI : MeasurableSet I := ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      (cutComponent_open Δ F z)).preimage continuous_subtype_val |>.measurableSet
    let νI := Measure.restrict ν I
    have hsmall (c : ParabolicCuspClass Γ) :
        νI (frontier (V c) ∩ closure D) ≤ ENNReal.ofReal (2 * Real.sinh e) := by
      change Measure.restrict ν I _ ≤ _
      rw [Measure.restrict_apply' hI]
      exact (measure_mono (inter_subset_left.trans inter_subset_left)).trans (hlen c)
    have hbound := measure_frontier_after_finite_strip_assignment_le νI D V
      ∅ Finset.univ hD hV (by simp) hdisj
    simp [assignedRelativeSide] at hbound
    rw [← Measure.restrict_apply' hI, ← Measure.restrict_apply' hI]
    simpa only [D', U, closure_iUnion_of_finite] using
      hbound.trans (add_le_add (measure_mono sdiff_subset)
        (Finset.sum_le_sum fun c _ => hsmall c))
  · have hbound := area_change_after_finite_strip_assignment μ D V ∅ Finset.univ
    simpa [assignedRelativeSide, D', U, harea] using hbound

/-- The paper's cusp truncation error can be made arbitrarily small in the
actual interior perimeter and in the smaller of the two side areas. -/
theorem finiteCut_relative_interface_compact_truncation {D : Set X} (hD : IsOpen D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e ≤ coreDepth ∧
      let D' := D \ closure (⋃ c : ParabolicCuspClass Γ, Subtype.val ⁻¹' cuspClassRegionAt Γ e c)
      D' ⊆ D ∧ IsOpen D' ∧ IsCompact (closure D') ∧
      ν (frontier D' ∩ I) ≤ ν (frontier D ∩ I) + ENNReal.ofReal ε ∧
      min (Measure.real μ D) (Measure.real μ univ - Measure.real μ D) - ε ≤
        min (Measure.real μ D') (Measure.real μ univ - Measure.real μ D') := by
  classical
  let : Finite (ParabolicCuspClass Γ) := finite_finiteCutCuspClasses Δ F z hz hf
  let := Fintype.ofFinite (ParabolicCuspClass Γ)
  let n : ℝ := Fintype.card (ParabolicCuspClass Γ)
  let a := ε / (4 * (n + 1))
  let e := min coreDepth (Real.arsinh a)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ha : 0 < a := by dsimp [a]; positivity
  have har : 0 < Real.arsinh a := by
    rw [← Real.arsinh_sinh 0, Real.arsinh_lt_arsinh, Real.sinh_zero]
    exact ha
  have he : 0 < e := lt_min (finiteCutCoreDepth_pos Δ F z hz) har
  have hed : e ≤ coreDepth := min_le_left _ _
  have hb : Real.sinh e ≤ a := (Real.sinh_le_sinh.mpr (min_le_right _ _)).trans_eq
    (Real.sinh_arsinh a)
  have hv : n * (2 * Real.sinh e) ≤ ε := by
    calc
      _ ≤ n * (2 * a) := by gcongr
      _ ≤ (n + 1) * (2 * a) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by dsimp [a]; field_simp; ring
      _ ≤ ε := by linarith
  let D' : Set X := D \ closure (⋃ c : ParabolicCuspClass Γ,
    Subtype.val ⁻¹' cuspClassRegionAt Γ e c)
  obtain ⟨hOpen, hCompact, hLen, hArea⟩ :=
    finiteCut_relative_interface_cusp_truncation Δ F z hz hf hs hd hD e he hed
  change ν (frontier D' ∩ I) ≤ _ at hLen
  change |Measure.real μ D' - Measure.real μ D| ≤ _ at hArea
  have hsum : (∑ c : ParabolicCuspClass Γ, (2 * Real.sinh e : ℝ)) ≤ ε := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n] using hv
  have hsum' : (∑ c : ParabolicCuspClass Γ, ENNReal.ofReal (2 * Real.sinh e)) ≤
      ENNReal.ofReal ε := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [← ENNReal.ofReal_natCast (Fintype.card (ParabolicCuspClass Γ)),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    change ENNReal.ofReal (n * (2 * Real.sinh e)) ≤ _
    exact ENNReal.ofReal_le_ofReal hv
  refine ⟨e, he, hed, sdiff_subset, hOpen, hCompact,
    hLen.trans (add_le_add le_rfl hsum'), ?_⟩
  have ha' := hArea.trans hsum
  have hm := abs_min_sub_min_le_max (Measure.real μ D') (Measure.real μ univ - Measure.real μ D')
    (Measure.real μ D) (Measure.real μ univ - Measure.real μ D)
  rw [show Measure.real μ univ - Measure.real μ D' - (Measure.real μ univ - Measure.real μ D) =
      -(Measure.real μ D' - Measure.real μ D) by ring, abs_neg, max_self] at hm
  linarith [(neg_le_of_abs_le (hm.trans ha'))]

end WP.Spectral.RelativeGeodesic
