import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningProof
import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualSimpleCollarAxisAvoidance
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars

/-! Two-sided walls around the actual interior geodesics of a convex cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped ENNReal MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FreeLoops
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.V5.Stage1.FermiCollar WP.External.HyperbolicPacking

namespace WP.Spectral.RelativeGeodesic

private theorem compact_primitive_trace {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (c : Classes.Primitive Γ) :
    IsCompact (Classes.trace Γ c) := by
  let u := Classes.representative Γ c
  let f := OrbitSurface.projection Γ ∘ u.axis
  let γ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hp : Function.Periodic f u.period := by
    intro t
    have h := u.translates t
    rw [hdeck, deckEquiv_apply] at h
    change OrbitSurface.projection Γ (u.axis (t + u.period)) =
      OrbitSurface.projection Γ (u.axis t)
    rw [← h]
    exact OrbitSurface.projection_smul Γ γ _
  have he : Classes.trace Γ c = f '' Icc 0 u.period := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      have hm := toIcoMod_mem_Ico' u.period_pos t
      exact ⟨toIcoMod u.period_pos 0 t, ⟨hm.1, hm.2.le⟩,
        hp.sub_zsmul_eq (toIcoDiv u.period_pos 0 t)⟩
    · rintro _ ⟨t, _, rfl⟩
      exact ⟨u.axis t, ⟨t, rfl⟩, rfl⟩
  rw [he]
  exact isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp u.isometry.continuous)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "wall" => finiteCutTrace Δ hf F hs hd z hz

/-- The physical two-sided neighborhoods are obtained by taking a thin
subcollar inside the actual interior of the convex cut. -/
theorem finiteCut_geodesicWalls :
    CutGeodesicWallInput Δ hf F hs hd z hz := by
  intro S hAxes hDisjoint c hc
  let u := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic Γ u γ hdeck
  let A := axialFermiChart γ hγ
  let q : ℝ × ℝ → OrbitSurface Γ := OrbitSurface.projection Γ ∘ A.symm
  let w := Real.arsinh (1 / Real.sinh (translationLength γ / 2))
  have hw : 0 < w := Real.arsinh_pos_iff.mpr (one_div_pos.mpr
    (Real.sinh_pos_iff.mpr (by linarith [translationLength_pos γ hγ])))
  have hTrace : Classes.trace Γ c =
      OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ) :=
    representedAxis_projected_trace_eq Γ u γ hγ hdeck
  have hCompact := compact_primitive_trace c
  have hC : Classes.trace Γ c ⊆ interior (imageDomain Γ C) := by
    rw [← componentOrbitImage_eq_domain_interior Δ F z hz]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, (hAxes c hc).1 hy, rfl⟩
  obtain ⟨R, hR, hRD⟩ := hCompact.exists_thickening_subset_open isOpen_interior hC
  let ρ := min R w
  have hρ : 0 < ρ := lt_min hR hw
  let ballStrip : Set (ℝ × ℝ) := {p | |p.1| < ρ}
  let leftStrip := Ioo (-ρ) 0 ×ˢ (univ : Set ℝ)
  let rightStrip := Ioo 0 ρ ×ˢ (univ : Set ℝ)
  let N := q '' ballStrip
  let L := q '' leftStrip
  let R' := q '' rightStrip
  have hCont : Continuous q := (OrbitSurface.continuous_projection Γ).comp A.symm.continuous
  have hOpen : IsOpen N := by
    apply ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.comp A.symm.isOpenMap)
    exact isOpen_lt continuous_fst.abs continuous_const
  have hBall : N = thickening ρ (Classes.trace Γ c) := by
    have hImage : A.symm '' ballStrip = {p | infDist p (range (hyperbolicAxis γ hγ)) < ρ} := by
      ext p
      rw [mem_ofPred_eq, actual_upstairs_distance_Fermi]
      change p ∈ A.symm '' ballStrip ↔ A p ∈ ballStrip
      constructor
      · rintro ⟨q, hq, rfl⟩
        simpa only [A.apply_symm_apply] using hq
      · exact fun hp => ⟨A p, hp, A.symm_apply_apply p⟩
    change (fun p => OrbitSurface.projection Γ (A.symm p)) '' ballStrip = _
    rw [← image_image (OrbitSurface.projection Γ) A.symm ballStrip, hImage,
      projection_image_metric_tube _ _ (range_nonempty _) _, ← hTrace]
    ext p
    exact (mem_thickening_iff_infDist_lt (hTrace ▸ (range_nonempty _).image _)).symm
  have hND : N ⊆ imageDomain Γ C :=
    hBall ▸ (thickening_mono (min_le_left _ _) _).trans (hRD.trans interior_subset)
  have hWN : Classes.trace Γ c ⊆ N :=
    hBall ▸ self_subset_thickening hρ _
  have hOwn (p : ℝ × ℝ) (hp : p ∈ ballStrip) (hn : p.1 ≠ 0) :
      q p ∉ Classes.trace Γ c := by
    rw [hTrace]
    apply actual_simple_collar_not_axis Γ (primitiveLoop Γ u)
      (primitiveLoop_simple_of_period_inj Γ u (hAxes c hc).2)
      (primitiveLift Γ u) (fun _ => rfl) γ (primitiveLift_endpoints Γ u) hγ (A.symm p)
    · change |(A (A.symm p)).1| < w
      rw [A.apply_symm_apply]
      exact hp.trans_le (min_le_right _ _)
    · change (A (A.symm p)).1 ≠ 0
      rwa [A.apply_symm_apply]
  have hAxisCoord (p : ℝ × ℝ) (hp : p.1 = 0) : q p ∈ Classes.trace Γ c := by
    rw [hTrace]
    refine ⟨A.symm p, ?_, rfl⟩
    have hClosed : IsClosed (range (hyperbolicAxis γ hγ)) :=
      (isometry_hyperbolicAxis γ hγ).isClosedEmbedding.isClosed_range
    rw [hClosed.mem_iff_infDist_zero (range_nonempty _), actual_upstairs_distance_Fermi]
    change |(A (A.symm p)).1| = 0
    rw [A.apply_symm_apply, hp, abs_zero]
  have hLeftStrip : leftStrip ⊆ ballStrip := fun p hp => abs_lt.mpr ⟨hp.1.1, hp.1.2.trans hρ⟩
  have hRightStrip : rightStrip ⊆ ballStrip := fun p hp =>
    abs_lt.mpr ⟨(neg_neg_of_pos hρ).trans hp.1.1, hp.1.2⟩
  have hDec : N \ Classes.trace Γ c = L ∪ R' := by
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hn⟩
      rcases lt_trichotomy p.1 0 with hleft | hzero | hright
      · exact Or.inl ⟨p, ⟨⟨(abs_lt.mp hp).1, hleft⟩, mem_univ _⟩, rfl⟩
      · exact False.elim (hn (hAxisCoord p hzero))
      · exact Or.inr ⟨p, ⟨⟨hright, (abs_lt.mp hp).2⟩, mem_univ _⟩, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨mem_image_of_mem _ (hLeftStrip hp), hOwn p (hLeftStrip hp) hp.1.2.ne⟩
      · exact ⟨mem_image_of_mem _ (hRightStrip hp), hOwn p (hRightStrip hp) hp.1.1.ne'⟩
  let val : X → OrbitSurface Γ := Subtype.val
  have hVal : IsEmbedding val := IsEmbedding.subtypeVal
  have hValRange : range val = imageDomain Γ C := Subtype.range_coe
  have hPreImage (U : Set (OrbitSurface Γ)) (hU : U ⊆ imageDomain Γ C) :
      val '' (val ⁻¹' U) = U :=
    image_preimage_eq_of_subset (hValRange.symm ▸ hU)
  have hTraceAmbientDisjoint : ∀ j ∈ S, c ≠ j →
      Disjoint (Classes.trace Γ c) (Classes.trace Γ j) := by
    intro j hj hne
    rw [← finiteCutTrace_values Δ hf F hs hd z hz c,
      ← finiteCutTrace_values Δ hf F hs hd z hz j]
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact disjoint_left.mp (hDisjoint c hc j hj hne) hx (hVal.injective hxy ▸ hy)
  have hAvoidOther (p : ℝ × ℝ) (hp : p ∈ ballStrip) {j : Classes.Primitive Γ}
      (hj : j ∈ S) (hne : c ≠ j) : q p ∉ Classes.trace Γ j := by
    have hDis := primitiveAxis_standard_collars_disjoint Γ u (Classes.representative Γ j)
      (primitiveLoop_simple_of_period_inj Γ u (hAxes c hc).2)
      (primitiveLoop_simple_of_period_inj Γ _ (hAxes j hj).2)
      (hTraceAmbientDisjoint j hj hne)
    have hQ : infDist (q p) (Classes.trace Γ c) < w := by
      have hpN : q p ∈ thickening ρ (Classes.trace Γ c) := hBall ▸ mem_image_of_mem _ hp
      have hpρ := (mem_thickening_iff_infDist_lt
        (hTrace ▸ (range_nonempty _).image _)).1 hpN
      exact hpρ.trans_le (min_le_right _ _)
    intro hjTrace
    apply disjoint_left.mp hDis
    · change infDist (q p) (Classes.trace Γ c) <
        Real.arsinh (1 / Real.sinh (u.period / 2))
      rw [representedAxis_period_eq Γ u γ hdeck]
      exact hQ
    · change infDist (q p) (Classes.trace Γ j) <
        Real.arsinh (1 / Real.sinh (Classes.length Γ j / 2))
      rw [infDist_zero_of_mem hjTrace]
      exact Real.arsinh_pos_iff.mpr (one_div_pos.mpr
        (Real.sinh_pos_iff.mpr (by linarith [Classes.length_pos Γ j])))
  have hAvoid (T : Set (ℝ × ℝ)) (hT : T ⊆ ballStrip)
      (hZ : ∀ p ∈ T, p.1 ≠ 0) :
      Disjoint (q '' T) (⋃ j ∈ S, Classes.trace Γ j) := by
    apply disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ hU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hU
    obtain ⟨hj, hQ⟩ := mem_iUnion.mp hj
    by_cases he : c = j
    · subst j
      exact hOwn p (hT hp) (hZ p hp) hQ
    · exact hAvoidOther p (hT hp) hj he hQ
  have hCl (T : Set (ℝ × ℝ)) (hT : ∀ s : ℝ, (0, s) ∈ closure T) :
      Classes.trace Γ c ⊆ closure (q '' T) := by
    rw [hTrace]
    rintro _ ⟨y, hy, rfl⟩
    have hDar := infDist_zero_of_mem hy
    rw [actual_upstairs_distance_Fermi, abs_eq_zero] at hDar
    apply image_closure_subset_closure_image hCont
    refine ⟨(0, (A y).2), hT _, ?_⟩
    have hPair : (0, (A y).2) = A y := Prod.ext hDar.symm rfl
    change OrbitSurface.projection Γ (A.symm (0, (A y).2)) = _
    rw [hPair, A.symm_apply_apply]
  have hLCl := hCl leftStrip (fun s => by
    rw [closure_prod_eq, closure_Ioo (neg_neg_of_pos hρ).ne, closure_univ]
    exact ⟨⟨neg_nonpos.mpr hρ.le, le_rfl⟩, mem_univ _⟩)
  have hRCl := hCl rightStrip (fun s => by
    rw [closure_prod_eq, closure_Ioo hρ.ne, closure_univ]
    exact ⟨⟨le_rfl, hρ.le⟩, mem_univ _⟩)
  have hTracePre (j : Classes.Primitive Γ) :
      val ⁻¹' Classes.trace Γ j = (wall j : Set X) := by
    have h := finiteCutTrace_values Δ hf F hs hd z hz j
    change val '' (wall j : Set X) = Classes.trace Γ j at h
    rw [← h]
    exact preimage_image_eq (wall j : Set X) hVal.injective
  have hCarrier : val ⁻¹' (⋃ j ∈ S, Classes.trace Γ j) =
      (⋃ j ∈ S, (wall j : Set X)) := by
    simp only [preimage_iUnion, hTracePre]
  change Nonempty (TwoSidedWall (wall c : Set X) (⋃ j ∈ S, (wall j : Set X)))
  refine ⟨⟨val ⁻¹' N, val ⁻¹' L, val ⁻¹' R',
    hOpen.preimage continuous_subtype_val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hTracePre]; exact preimage_mono hWN
  · rw [← hTracePre]
    exact congrArg (fun U : Set (OrbitSurface Γ) => val ⁻¹' U) hDec
  · apply hVal.isInducing.isPreconnected_image.mp
    rw [hPreImage L ((image_mono hLeftStrip).trans hND)]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ hCont.continuousOn
  · apply hVal.isInducing.isPreconnected_image.mp
    rw [hPreImage R' ((image_mono hRightStrip).trans hND)]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ hCont.continuousOn
  · rw [← hCarrier]
    exact Disjoint.preimage val (hAvoid leftStrip hLeftStrip (fun _ h => h.1.2.ne))
  · rw [← hCarrier]
    exact Disjoint.preimage val (hAvoid rightStrip hRightStrip (fun _ h => h.1.1.ne'))
  · rw [← hTracePre, hVal.closure_eq_preimage_closure_image,
      hPreImage L ((image_mono hLeftStrip).trans hND)]
    exact preimage_mono hLCl
  · rw [← hTracePre, hVal.closure_eq_preimage_closure_image,
      hPreImage R' ((image_mono hRightStrip).trans hND)]
    exact preimage_mono hRCl


/-- The (M.2) reduction with the actual two-sided geodesic neighborhoods
constructed from the formalized simple-curve collars. -/
theorem finiteCut_straightening_of_terminal_placement
    (hPlace : CutTerminalIsotopyInput Δ hf F hs hd z hz)
    (hTransport : SignedCutTransport Γ C) (hArclength : StraighteningArclength Γ C) :
    FiniteCutStraightening Δ hf F hs hd z hz :=
  finiteCut_straightening_of_terminal_isotopies Δ hf F hs hd z hz hPlace
    (finiteCut_geodesicWalls Δ hf F hs hd z hz) hTransport hArclength

end WP.Spectral.RelativeGeodesic
