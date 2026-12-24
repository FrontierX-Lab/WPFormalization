import Papers.WP.Proof.Geometry.ActualFiniteCutFullBoundary
import Papers.WP.Proof.Geometry.HyperbolicAxisOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge Axial ConvexDomain WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicBoundary

/-- The original affine axis equation has the sign of the genuine framed real coordinate. -/
lemma boundaryAffine_positive_factor (P : SL(2, ℝ)) (y : ℍ) :
    ∃ k : ℝ, 0 < k ∧ boundaryAxisAffine P (klein y) = k * (P⁻¹ • y).re := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹
  let k := (2 * mobiusEnergy g y / kleinDenom y) * (2 / kleinDenom (P⁻¹ • y))
  refine ⟨k, mul_pos (div_pos (mul_pos (by norm_num) (mobiusEnergy_pos g y)) (kleinDenom_pos y))
    (div_pos (by norm_num) (kleinDenom_pos _)), ?_⟩
  rw [boundaryAxisAffine_numerator, kleinActionNumer_klein]
  simp only [Complex.smul_re, smul_eq_mul]
  change (2 * mobiusEnergy g y / kleinDenom y) *
    (2 * (P⁻¹ • y).re / kleinDenom (P⁻¹ • y)) = _
  dsimp only [k]
  ring

lemma boundaryAffine_neg_iff (P : SL(2, ℝ)) (y : ℍ) :
    boundaryAxisAffine P (klein y) < 0 ↔ (P⁻¹ • y).re < 0 := by
  obtain ⟨k, hk, he⟩ := boundaryAffine_positive_factor P y
  rw [he]
  constructor
  · intro h
    by_contra hn
    exact (mul_nonneg hk.le (le_of_not_gt hn)).not_gt h
  · exact mul_neg_of_pos_of_neg hk

lemma boundaryAffine_pos_iff (P : SL(2, ℝ)) (y : ℍ) :
    0 < boundaryAxisAffine P (klein y) ↔ 0 < (P⁻¹ • y).re := by
  obtain ⟨k, hk, he⟩ := boundaryAffine_positive_factor P y
  rw [he]
  constructor
  · intro h
    by_contra hn
    exact (mul_nonpos_of_nonneg_of_nonpos hk.le (le_of_not_gt hn)).not_gt h
  · exact mul_pos hk

/-- Each selected genuine open side is connected, by the original open Klein chart. -/
lemma affine_open_side_preconnected (f : ℂ →ᴬ[ℝ] ℝ) :
    IsPreconnected {y : ℍ | f (klein y) < 0} := by
  let A := ball (0 : ℂ) 1 ∩ {w | f w < 0}
  have hc : Convex ℝ A := (convex_ball _ _).inter
    ((convex_Iio (0 : ℝ)).affine_preimage f.toAffineMap)
  have hr : A ⊆ range klein := by
    intro w hw
    exact ⟨kleinHomeomorph.symm ⟨w, hw.1⟩,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw.1⟩)⟩
  have hh := hc.isPreconnected.preimage_of_isOpenMap klein_injective
    klein_chart_openEmbedding.isOpenMap hr
  have he : klein ⁻¹' A = {y : ℍ | f (klein y) < 0} := by
    ext y
    simp only [mem_preimage, A, mem_inter_iff, mem_ofPred_eq,
      show klein y ∈ ball (0 : ℂ) 1 by simpa using klein_norm_lt_one y, true_and]
  exact he ▸ hh

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]

/-- Freeness and real SL orientation exclude exchanging the sides of a preserved line. -/
theorem line_stabilizer_real_sign (P : SL(2, ℝ)) (η : Δ)
    (hpres : ∀ t : ℝ, (η : SL(2, ℝ)) • conjugateAxis P t ∈ range (conjugateAxis P))
    (y : ℍ) :
    ((P⁻¹ • ((η : SL(2, ℝ)) • y)).re < 0 ↔ (P⁻¹ • y).re < 0) ∧
    (0 < (P⁻¹ • ((η : SL(2, ℝ)) • y)).re ↔ 0 < (P⁻¹ • y).re) := by
  let M : SL(2, ℝ) := P⁻¹ * η * P
  have hm (t : ℝ) : M • axis t ∈ range axis := by
    obtain ⟨s, hs⟩ := hpres t
    refine ⟨s, ?_⟩
    have he := congrArg (fun w : ℍ => P⁻¹ • w) hs
    simpa only [M, conjugateAxis, mul_smul, inv_smul_smul] using he
  have ht : 2 ≤ |Matrix.trace M.val| := by
    have he : Matrix.trace M.val = Matrix.trace (η : SL(2, ℝ)).val := by
      simpa only [M, inv_inv] using trace_conjugate (η : SL(2, ℝ)) P⁻¹
    rw [he]
    exact FreeLoops.abs_trace_ge_two Δ η
  obtain ⟨hb, hc⟩ := offDiagonal_zero_of_diameter M ht (diameter_of_axis_range M hm)
  have hdet : M 0 0 * M 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hb, hc, zero_mul, sub_zero] using M.property
  have hd : M 1 1 ≠ 0 := by intro he; rw [he, mul_zero] at hdet; norm_num at hdet
  have he (v : ℍ) : (M • v).re = v.re / (M 1 1)^2 := by
    rw [specialLinear_smul_re]
    simp only [hb, hc, zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
    congr 1
    calc
      M 0 0 * v.re * M 1 1 = (M 0 0 * M 1 1) * v.re := by ring
      _ = v.re := by rw [hdet, one_mul]
  have hy : P⁻¹ • ((η : SL(2, ℝ)) • y) = M • (P⁻¹ • y) := by
    simp only [M, mul_smul, smul_inv_smul]
  rw [hy, he]
  constructor
  · rw [div_lt_iff₀ (sq_pos_of_ne_zero hd), zero_mul]
  · rw [lt_div_iff₀ (sq_pos_of_ne_zero hd), zero_mul]

/-- Center selection is not changed: the same actual line side is preserved pointwise in sign. -/
theorem line_stabilizer_oriented_side (P : SL(2, ℝ)) (η : Δ)
    (hpres : ∀ t : ℝ, (η : SL(2, ℝ)) • conjugateAxis P t ∈ range (conjugateAxis P))
    (z y : ℍ) :
    centerOrientedAffine (boundaryAxisAffine P) (klein z)
      (klein ((η : SL(2, ℝ)) • y)) < 0 ↔
      centerOrientedAffine (boundaryAxisAffine P) (klein z) (klein y) < 0 := by
  classical
  unfold centerOrientedAffine
  split_ifs
  · rw [boundaryAffine_neg_iff, boundaryAffine_neg_iff]
    exact (line_stabilizer_real_sign Δ P η hpres y).1
  · simp only [ContinuousAffineMap.neg_apply, neg_lt_zero]
    rw [boundaryAffine_pos_iff, boundaryAffine_pos_iff]
    exact (line_stabilizer_real_sign Δ P η hpres y).2

variable [DiscreteTopology Δ]

/-- A genuine cut lift meeting this frontier is the entire complete boundary line. -/
theorem cut_lift_whole_frontier (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ F) (γ : Δ)
    (x : ℍ) (hxL : x ∈ axisLift Δ c γ) (hxF : x ∈ frontier (pieceDomain Δ F z)) :
    axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z) := by
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  obtain ⟨P, hxP, hP⟩ := normalized_complete_boundary _ hgeo x hxF
  obtain ⟨s, hse⟩ := hxP
  obtain ⟨r, hr, hball⟩ := cut_line_neighborhood Δ F hs hd (axisLift Δ c γ)
    ⟨c, hc, γ, rfl⟩ x hxL
  have hopen : IsOpen ((conjugateAxis P) ⁻¹' ball x r) :=
    isOpen_ball.preimage (isometry_conjugateAxis P).continuous
  have hsB : conjugateAxis P s ∈ ball x r := hse.symm ▸ mem_ball_self hr
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen s hsB
  let t := s + ε / 2
  have htB : conjugateAxis P t ∈ ball x r := by
    apply hb
    change |s + ε / 2 - s| < ε
    rw [show s + ε / 2 - s = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith
  have hst : s ≠ t := by dsimp only [t]; linarith
  have hto (u : ℝ) (hu : conjugateAxis P u ∈ ball x r) :
      conjugateAxis P u ∈ range (conjugateAxis (liftFrame Δ c γ)) := by
    rw [← axisLift_eq_normalized]
    exact (hball.subset ⟨hu, pieceDomain_frontier_subset_cut Δ F z hz (hP (mem_range_self u))⟩).2
  have he := geodesicLine_eq_of_subset P (liftFrame Δ c γ)
    (geodesicLine_subset_of_two_points P _ hst (hto s hsB) (hto t htB))
  rw [axisLift_eq_normalized, ← he]
  exact hP

/-- Real line-side preservation and the proved full germ force preservation of the
unique adjacent actual cut component. No invariance of C under η is assumed. -/
theorem boundary_line_stabilizer_mem_pieceStabilizer (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ F) (γ η : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z))
    (hpres : ∀ t : ℝ, (η : SL(2, ℝ)) • conjugateAxis (liftFrame Δ c γ) t ∈
      range (conjugateAxis (liftFrame Δ c γ))) : η ∈ pieceStabilizer Δ F z := by
  let P := liftFrame Δ c γ
  let x := conjugateAxis P 0
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein z)
  have hxL : x ∈ axisLift Δ c γ := (axisLift_eq_normalized Δ c γ).symm ▸ mem_range_self 0
  have hηxL : (η : SL(2, ℝ)) • x ∈ axisLift Δ c γ :=
    (axisLift_eq_normalized Δ c γ).symm ▸ hpres 0
  obtain ⟨d, δ, r, hdF, hr, hηxQ, hgz, hg⟩ :=
    pieceDomain_full_halfplane_germ Δ F hs hd z hz _ (hL hηxL)
  let Q := liftFrame Δ d δ
  let g := centerOrientedAffine (boundaryAxisAffine Q) (klein z)
  have heL : axisLift Δ c γ = axisLift Δ d δ := by
    by_contra hn
    exact Set.disjoint_left.mp
      (liftLines_pairwise_disjoint Δ F hs hd ⟨c, hc, γ, rfl⟩ ⟨d, hdF, δ, rfl⟩ hn)
      hηxL ((axisLift_eq_normalized Δ d δ).symm ▸ hηxQ)
  have hn (y : ℍ) (hy : f (klein y) < 0) : g (klein y) ≠ 0 := by
    intro he
    have hyQ := (boundaryAxisAffine_zero_iff Q y).mp
      ((centerOrientedAffine_zero _ _ _).mp he)
    have hyP : y ∈ range (conjugateAxis P) := by
      rw [← axisLift_eq_normalized, heL, axisLift_eq_normalized]
      exact hyQ
    have hzero : f (klein y) = 0 := (centerOrientedAffine_zero _ _ _).mpr
      ((boundaryAxisAffine_zero_iff P y).mpr hyP)
    exact (ne_of_lt hy) hzero
  have hzside := component_oriented_strict Δ F z hz c hc γ z (mem_cutComponent Δ F z hz)
  have hsign (y : ℍ) (hy : f (klein y) < 0) : g (klein y) < 0 := by
    have hh := same_strict_sign (affine_open_side_preconnected f) (fun w => g (klein w))
      (g.continuous.comp continuous_klein).continuousOn hn z y hzside hy
    rcases hh with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact (hgz.not_gt hpos).elim
    · exact hneg
  have hxcl : x ∈ closure (cutComponent Δ F z) :=
    (pieceDomain_closed Δ F z).frontier_subset (hL hxL)
  have hηcl : (η : SL(2, ℝ)) • x ∈
      closure ((fun y : ℍ => (η : SL(2, ℝ)) • y) '' cutComponent Δ F z) :=
    mem_closure_image (isometry_smul ℍ (η : SL(2, ℝ))).continuous.continuousAt hxcl
  let N := klein ⁻¹' ball (klein ((η : SL(2, ℝ)) • x)) r
  have hN : IsOpen N := isOpen_ball.preimage continuous_klein
  obtain ⟨v, hvN, u, hu, rfl⟩ := mem_closure_iff.mp hηcl N hN (mem_ball_self hr)
  have huside := component_oriented_strict Δ F z hz c hc γ u hu
  have hηside := (line_stabilizer_oriented_side Δ P η hpres z u).mpr huside
  obtain ⟨w, hw, hew⟩ := (hg _ hvN).1.mpr (hsign _ hηside)
  apply mem_pieceStabilizer_of_point Δ F z η u hu
  change (η : SL(2, ℝ)) • u ∈ cutComponent Δ F z
  have hewu : w = (η : SL(2, ℝ)) • u := klein_injective hew
  rw [← hewu]
  exact hw

/-- This is the original translated unit-speed primitive axis, on the original H carrier. -/
def cutLiftAxis (c : Classes.Primitive Δ) (γ : Δ) (t : ℝ) : ℍ :=
  γ • (Classes.representative Δ c).axis t

/-- The original primitive generator, conjugated by the actual deck translate. -/
def cutLiftGenerator (c : Classes.Primitive Δ) (γ : Δ) : Δ :=
  γ * (deckEquiv Δ).symm (Classes.representative Δ c).deck * γ⁻¹

omit [IsCancelSMul Δ ℍ] [DiscreteTopology Δ] in
lemma cutLiftAxis_isometry (c : Classes.Primitive Δ) (γ : Δ) :
    Isometry (cutLiftAxis Δ c γ) :=
  (OrbitSurface.isometry_action Δ γ).comp (Classes.representative Δ c).isometry

omit [IsCancelSMul Δ ℍ] [DiscreteTopology Δ] in
lemma cutLiftAxis_range (c : Classes.Primitive Δ) (γ : Δ) :
    range (cutLiftAxis Δ c γ) = axisLift Δ c γ := by
  ext x
  exact (mem_axisLift Δ c γ x).symm

omit [DiscreteTopology Δ] in
lemma cutLiftGenerator_translates (c : Classes.Primitive Δ) (γ : Δ) (t : ℝ) :
    (cutLiftGenerator Δ c γ : SL(2, ℝ)) • cutLiftAxis Δ c γ t =
      cutLiftAxis Δ c γ (t + Classes.length Δ c) := by
  let u := Classes.representative Δ c
  let a : Δ := (deckEquiv Δ).symm u.deck
  have htrans (s : ℝ) : (a : SL(2, ℝ)) • u.axis s = u.axis (s + u.period) := by
    have h := u.translates s
    rw [show u.deck = deckEquiv Δ a from ((deckEquiv Δ).apply_symm_apply u.deck).symm,
      deckEquiv_apply] at h
    exact h
  change ((γ : SL(2, ℝ)) * a * (γ : SL(2, ℝ))⁻¹) • ((γ : SL(2, ℝ)) • u.axis t) = _
  rw [mul_smul, mul_smul, inv_smul_smul, htrans]
  rfl

/-- The original generator truly belongs to the actual adjacent component stabilizer. -/
theorem cutLiftGenerator_mem_pieceStabilizer (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ F) (γ : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z)) :
    cutLiftGenerator Δ c γ ∈ pieceStabilizer Δ F z := by
  apply boundary_line_stabilizer_mem_pieceStabilizer Δ F hs hd z hz c hc γ _ hL
  intro t
  have ht : conjugateAxis (liftFrame Δ c γ) t ∈ range (cutLiftAxis Δ c γ) := by
    rw [cutLiftAxis_range, axisLift_eq_normalized]
    exact mem_range_self t
  obtain ⟨s, hs⟩ := ht
  rw [← hs]
  have hh := cutLiftGenerator_translates Δ c γ s
  rw [hh]
  rw [← axisLift_eq_normalized, ← cutLiftAxis_range]
  exact mem_range_self _

end WP.Geometry.HyperbolicModel.FiniteCut
