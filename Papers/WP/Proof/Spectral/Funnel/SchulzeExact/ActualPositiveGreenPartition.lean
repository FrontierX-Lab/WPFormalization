import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWaistRadialPlateaus
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCuspRadialPlateaus
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualShortWallCuspRegions

/-! The actual attached marked waist and all actual ordinary cusps give
one compact interior plus the disjoint end rows of the early Green trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps

/-- A compact original convex-core truncation at one positive depth
remains compact at every positive depth after adding actual cusp bands. -/
theorem isCompact_actual_core_at_every_cusp_depth
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Finite (ParabolicCuspClass Γ)] (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (e₀ e : ℝ) (he₀ : 0 < e₀) (he : 0 < e)
    (hCore : IsCompact (imageDomain Γ C \ parabolicThinPart Γ e₀)) :
    IsCompact (imageDomain Γ C \ parabolicThinPart Γ e) := by
  have hBands (c : ParabolicCuspClass Γ) :
      IsCompact (closure (cuspClassRegionAt Γ e₀ c \ cuspClassRegionAt Γ e c)) := by
    rw [cuspClassRegionAt_representative Γ e₀ c,cuspClassRegionAt_representative Γ e c]
    exact isCompact_closure_cuspRegion_sdiff Γ (cuspClassPrimitive Γ c).val
      (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
      (cuspClassShift_ne_zero Γ c) e e₀ he he₀
  have hC : IsClosed (imageDomain Γ C) := by
    rw [← (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.isClosed_preimage,
      preimage_imageDomain Γ C hInv]
    exact hc
  apply (hCore.union (isCompact_iUnion hBands)).of_isClosed_subset
    (hC.sdiff (isOpen_parabolicThinPart Γ e))
  intro q hq
  by_cases hq₀ : q ∈ parabolicThinPart Γ e₀
  · rw [parabolicThinPart_eq_cuspClassRegions] at hq₀
    obtain ⟨c,hc⟩ := mem_iUnion.mp hq₀
    refine Or.inr (mem_iUnion.mpr ⟨c,subset_closure ⟨hc,?_⟩⟩)
    intro hDeep
    apply hq.2
    rw [parabolicThinPart_eq_cuspClassRegions]
    exact mem_iUnion.mpr ⟨c,hDeep⟩
  · exact Or.inl ⟨hq.1,hq₀⟩

set_option maxHeartbeats 800000 in
-- The positive waist and the literal cusp fibers are assembled over one finite index.
/-- At a sufficiently short positive physical boundary, the end cutoff
of the marked waist and all original ordinary cusps form one exact
squared localization on the original quotient. -/
theorem exists_actual_positive_green_partition_oriented
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (hl : translationLength (γ : SL(2, ℝ)) < 1 / 16)
    (e m : ℝ) (he : 0 < e) (hem : e < m) (hmQ : m < 1 / 4) :
    let T := OrbitSurface Γ
    let V := wallOutside C o ho i ∪ displacementRegion γ (1 / 4)
    let O : Option (ParabolicCuspClass Γ) → Set T :=
      fun j => j.elim (OrbitSurface.projection Γ '' V) (cuspClassRegionAt Γ (1 / 4))
    ∃ (θ : T → ℝ) (χ : Option (ParabolicCuspClass Γ) → T → ℝ) (k : ℝ),
      |k| = translationLength (γ : SL(2, ℝ)) ∧
      Continuous θ ∧ HasCompactSupport θ ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (θ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ j, Continuous (χ j) ∧ tsupport (χ j) ⊆ O j ∧
        ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ j q : ℂ)))
          UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ x ∈ V, χ none (OrbitSurface.projection Γ x) =
        physicalEndExteriorCutoff (-(1 / 32)) (-(1 / 64)) (k * (coordinates γ hγ x).1)) ∧
      (∀ c x, x ∈ displacementRegion (cuspClassPrimitive Γ c).val (1 / 4) →
        χ (some c) (OrbitSurface.projection Γ x) =
          physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
            ((classUnitFrame Γ c)⁻¹ • x).im) ∧
      (∀ c q, q ∈ cuspClassRegionAt Γ e c → χ (some c) q = 1) ∧
      (∀ q, θ q ^ 2 + ∑ j, χ j q ^ 2 = 1) ∧
      (∀ x : ℍ, x ∈ wallOutside C o ho i ↔ 0 < k * (coordinates γ hγ x).1) ∧
      ∀ x ∉ V, k * (coordinates γ hγ x).1 ≤ -(1 / 32) := by
  dsimp only
  classical
  let W := wallOutside C o ho i
  let V := W ∪ displacementRegion γ (1 / 4)
  let P := OrbitSurface.projection Γ
  obtain ⟨e₀,he₀,_,hCore₀,_,_⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  have hCore := isCompact_actual_core_at_every_cusp_depth Γ C hInv hc e₀ e he₀ he hCore₀
  let O : Option (ParabolicCuspClass Γ) → Set (OrbitSurface Γ) :=
    fun j => j.elim (P '' V) (cuspClassRegionAt Γ (1 / 4))
  let K : Option (ParabolicCuspClass Γ) → Set (OrbitSurface Γ) :=
    fun j => j.elim ((P '' closure W) ∪
      WP.Geometry.HyperbolicCusps.closedDisplacementImage Γ γ (1 / 4))
      (fun c => WP.Geometry.HyperbolicCusps.closedDisplacementImage Γ
        (cuspClassPrimitive Γ c).val (2 * m))
  let Dw := P '' (W ∪ displacementRegion γ (Real.arsinh (1 / 256)))
  let D : Option (ParabolicCuspClass Γ) → Set (OrbitSurface Γ) :=
    fun j => j.elim Dw (cuspClassRegionAt Γ e)
  let A : Option (ParabolicCuspClass Γ) → ℝ :=
    fun j => j.elim (-(1 / 32)) (fun _ => uniformHeight m)
  let B : Option (ParabolicCuspClass Γ) → ℝ :=
    fun j => j.elim (-(1 / 64)) (fun _ => uniformHeight e)
  obtain ⟨radialW,hwO,hwK,hwKO,hwDO,hwr,hwA,hwB,k,hk,hwRead,hwOut,hwOff⟩ :=
    exists_actual_short_waist_radial_plateaus_oriented Γ C hInv hc hconv hgeo o ho hOne
      γ hγ hPrim i hi hl
  have hC (c : ParabolicCuspClass Γ) :=
    exists_actual_unit_cusp_radial_plateaus Γ c (1 / 4) m e he hem hmQ le_rfl
  choose rc hcO hcK hcKO hcDO hcAB hcr hcA hcB hcRead using hC
  let r : Option (ParabolicCuspClass Γ) → OrbitSurface Γ → ℝ := fun j => j.elim radialW rc
  have hCompact : IsCompact (Dw ∪ parabolicThinPart Γ e)ᶜ := by
    have hOdw : IsOpen Dw := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      ((isOpen_wallOutside C o ho i).union (isOpen_displacementRegion γ _))
    apply hCore.of_isClosed_subset (hOdw.union (isOpen_parabolicThinPart Γ e)).isClosed_compl
    intro q hq
    refine ⟨?_,fun h => hq (Or.inr h)⟩
    by_contra h
    have hext : q ∈ P '' W :=
      (image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho hOne i).symm ▸ h
    exact hq (Or.inl (image_mono subset_union_left hext))
  have hFiniteCompact : IsCompact
      (⋃ j ∈ (Finset.univ : Finset (Option (ParabolicCuspClass Γ))), D j)ᶜ := by
    convert hCompact using 2
    ext q
    rw [mem_iUnion₂,parabolicThinPart_eq_cuspClassRegions]
    constructor
    · rintro ⟨j,_,hj⟩
      cases j with
      | none => exact Or.inl hj
      | some c => exact Or.inr (mem_iUnion.mpr ⟨c,hj⟩)
    · rintro (h | h)
      · exact ⟨none,Finset.mem_univ _,h⟩
      · obtain ⟨c,hc⟩ := mem_iUnion.mp h
        exact ⟨some c,Finset.mem_univ _,hc⟩
  have hCuspInside := (actual_parabolic_quarter_inside_short_wall_core Γ C hInv hc hconv hgeo
    o ho hOne γ hγ i hi (hl.trans (by norm_num)) hB hArea).trans interior_subset
  have hDisW := (actual_extended_waist_end_measurePreserving Γ C hInv hc hconv hgeo
    o ho hOne γ hγ hPrim i hi (1 / 4) le_rfl hCuspInside).2
  have hEmbed (c : ParabolicCuspClass Γ) :
      cuspClassRegionAt Γ (1 / 4) c ⊆ parabolicThinPart Γ (1 / 4) := by
    rw [parabolicThinPart_eq_cuspClassRegions]
    exact subset_iUnion _ c
  have hDis : ∀ j ∈ (Finset.univ : Finset (Option (ParabolicCuspClass Γ))),
      ∀ j' ∈ (Finset.univ : Finset (Option (ParabolicCuspClass Γ))),
        j ≠ j' → Disjoint (O j) (O j') := by
    intro j _ j' _ hne
    cases j with
    | none =>
      cases j' with
      | none => exact False.elim (hne rfl)
      | some c => exact hDisW.mono_right (hEmbed c)
    | some c =>
      cases j' with
      | none => exact (hDisW.mono_right (hEmbed c)).symm
      | some c' => exact cuspClassQuarterRegions_pairwiseDisjoint Γ (fun h => hne (congrArg some h))
  obtain ⟨θ,χ,hθ,hθK,hθSmooth,hχ,hSq⟩ :=
    exists_actual_squared_end_partition Γ Finset.univ O K D r A B
    (fun j _ => j.casesOn hwO hcO) (fun j _ => j.casesOn hwK hcK)
    (fun j _ => j.casesOn hwKO hcKO) (fun j _ => j.casesOn hwDO hcDO) hDis
    (fun j _ => j.casesOn hwA hcA) (fun j _ => j.casesOn hwB hcB)
    (fun j _ => j.casesOn (show -(1 / 32 : ℝ) < -(1 / 64) by norm_num) hcAB)
    (fun j _ => j.casesOn hwr hcr) hFiniteCompact
  refine ⟨θ,χ,k,hk,hθ,hθK,hθSmooth,?_,?_,?_,?_,hSq,hwOut,hwOff⟩
  · intro j
    exact ⟨(hχ j (Finset.mem_univ _)).1,(hχ j (Finset.mem_univ _)).2.1,
      (hχ j (Finset.mem_univ _)).2.2.1⟩
  · intro x hx
    have h := (hχ none (Finset.mem_univ _)).2.2.2.1 (P x) ⟨x,hx,rfl⟩
    change χ none (P x) = physicalEndExteriorCutoff _ _ (radialW (P x)) at h
    rwa [hwRead x hx] at h
  · intro c x hx
    have hOq : P x ∈ O (some c) := by
      change P x ∈ cuspClassRegionAt Γ (1 / 4) c
      rw [cuspClassRegionAt_representative]
      exact ⟨x,hx,rfl⟩
    have h := (hχ (some c) (Finset.mem_univ _)).2.2.2.1 (P x) hOq
    change χ (some c) (P x) = physicalEndExteriorCutoff _ _ (rc c (P x)) at h
    rwa [hcRead c x hx] at h
  · intro c q hq
    exact (hχ (some c) (Finset.mem_univ _)).2.2.2.2 q hq

/-- The actual positive Green partition preserves the original physical
cutoff formulas at the chosen fixed ordinary cusp depths. -/
theorem exists_actual_positive_green_partition
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (hl : translationLength (γ : SL(2, ℝ)) < 1 / 16)
    (e m : ℝ) (he : 0 < e) (hem : e < m) (hmQ : m < 1 / 4) :
    let T := OrbitSurface Γ
    let V := wallOutside C o ho i ∪ displacementRegion γ (1 / 4)
    let O : Option (ParabolicCuspClass Γ) → Set T :=
      fun j => j.elim (OrbitSurface.projection Γ '' V) (cuspClassRegionAt Γ (1 / 4))
    ∃ (θ : T → ℝ) (χ : Option (ParabolicCuspClass Γ) → T → ℝ) (k : ℝ),
      |k| = translationLength (γ : SL(2, ℝ)) ∧
      Continuous θ ∧ HasCompactSupport θ ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (θ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ j, Continuous (χ j) ∧ tsupport (χ j) ⊆ O j ∧
        ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ j q : ℂ)))
          UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ x ∈ V, χ none (OrbitSurface.projection Γ x) =
        physicalEndExteriorCutoff (-(1 / 32)) (-(1 / 64)) (k * (coordinates γ hγ x).1)) ∧
      (∀ c x, x ∈ displacementRegion (cuspClassPrimitive Γ c).val (1 / 4) →
        χ (some c) (OrbitSurface.projection Γ x) =
          physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
            ((classUnitFrame Γ c)⁻¹ • x).im) ∧
      (∀ c q, q ∈ cuspClassRegionAt Γ e c → χ (some c) q = 1) ∧
      ∀ q, θ q ^ 2 + ∑ j, χ j q ^ 2 = 1 := by
  obtain ⟨θ,χ,k,hk,hθ,hθK,hθSmooth,hχ,hReadW,hReadC,hPlateau,hSq,_,_⟩ :=
    exists_actual_positive_green_partition_oriented Γ C hInv hc hconv hgeo o ho hOne
      hB hArea γ hγ hPrim i hi hl e m he hem hmQ
  exact ⟨θ,χ,k,hk,hθ,hθK,hθSmooth,hχ,hReadW,hReadC,hPlateau,hSq⟩

end WP.V5.Spectral.SchulzeExact
