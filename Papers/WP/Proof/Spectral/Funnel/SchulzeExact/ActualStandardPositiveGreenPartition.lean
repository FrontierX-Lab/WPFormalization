import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveGreenPartition
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualStandardWaistRadialPlateaus

/-! An original positive waist of any length admits the required
squared Green partition using its true standard collar. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCompactCore WP.V5.Stage1.CoreDoubleSeam WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane ContDiff BigOperators

namespace WP.V5.Spectral.SchulzeExact

set_option maxHeartbeats 1200000 in
-- All plateaus descend on their actual quotient, and the compact remainder uses the original core.
/-- Original attached collars and disjoint original deeper cusp caps
produce the physical cutoffs at any sufficiently small prescribed depths. -/
theorem exists_actual_standard_positive_green_partition
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (R a b : ℝ) (hR : R ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (hb : 0 < b) (hba : b < a) (ha : a < translationLength (γ : SL(2, ℝ)) * Real.sinh R)
    (d m e : ℝ) (he : 0 < e) (hem : e < m) (hmd : m < d) (hd : d ≤ 1 / 4)
    (hDisjoint : Disjoint (OrbitSurface.projection Γ ''
      (wallOutside C o ho i ∪ {x : ℍ | infDist x i.val < R})) (parabolicThinPart Γ d)) :
    let W := wallOutside C o ho i
    let V := W ∪ {x : ℍ | infDist x i.val < R}
    let π := OrbitSurface.projection Γ
    let O (j : Option (ParabolicCuspClass Γ)) := j.elim (π '' V) (cuspClassRegionAt Γ d)
    ∃ (θ : OrbitSurface Γ → ℝ) (χ : Option (ParabolicCuspClass Γ) → OrbitSurface Γ → ℝ) (k : ℝ),
      |k| = translationLength (γ : SL(2, ℝ)) ∧ Continuous θ ∧ HasCompactSupport θ ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (θ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ j, Continuous (χ j) ∧ tsupport (χ j) ⊆ O j ∧
        ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ j q : ℂ)))
          UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ x ∈ V, χ none (π x) = physicalEndExteriorCutoff (-a) (-b) (k * (coordinates γ hγ x).1)) ∧
      (∀ c x, x ∈ displacementRegion (cuspClassPrimitive Γ c).val d →
        χ (some c) (π x) = physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
          ((classUnitFrame Γ c)⁻¹ • x).im) ∧
      (∀ c q, q ∈ cuspClassRegionAt Γ e c → χ (some c) q = 1) ∧
      (∀ q, θ q ^ 2 + ∑ j, χ j q ^ 2 = 1) ∧
      (∀ x : ℍ, x ∈ W ↔ 0 < k * (coordinates γ hγ x).1) ∧
      ∀ x ∉ V, k * (coordinates γ hγ x).1 ≤ -a := by
  dsimp only
  classical
  let W := wallOutside C o ho i
  let V := W ∪ {x : ℍ | infDist x i.val < R}
  let π := OrbitSurface.projection Γ
  let O (j : Option (ParabolicCuspClass Γ)) := j.elim (π '' V) (cuspClassRegionAt Γ d)
  let K (j : Option (ParabolicCuspClass Γ)) := j.elim
    ((π '' closure W) ∪ (π '' {x : ℍ | infDist x i.val ≤
      Real.arsinh (a / translationLength (γ : SL(2, ℝ)))}))
    (fun c => WP.Geometry.HyperbolicCusps.closedDisplacementImage Γ
      (cuspClassPrimitive Γ c).val (2 * m))
  let D (j : Option (ParabolicCuspClass Γ)) := j.elim (π '' W) (cuspClassRegionAt Γ e)
  let A (j : Option (ParabolicCuspClass Γ)) := j.elim (-a) (fun _ => uniformHeight m)
  let B (j : Option (ParabolicCuspClass Γ)) := j.elim (-b) (fun _ => uniformHeight e)
  obtain ⟨radialW,k,hk,hwK,hwKO,hwr,hwA,hwB,hwRead,hwOut,hwOff⟩ :=
    exists_actual_standard_waist_radial_plateaus Γ C hInv hc hconv hgeo o ho hOne γ hγ hPrim
      i hi R a b hR hb hba ha
  have hW : IsOpen (π '' W) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ (isOpen_wallOutside C o ho i)
  have hV : IsOpen (π '' V) := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    ((isOpen_wallOutside C o ho i).union (isOpen_lt (continuous_infDist_pt _) continuous_const))
  have hwDO : π '' W ⊆ π '' V := image_mono subset_union_left
  choose rc hcO hcK hcKO hcDO hcAB hcr hcA hcB hcRead using fun c =>
    exists_actual_unit_cusp_radial_plateaus Γ c d m e he hem hmd hd
  let radial (j : Option (ParabolicCuspClass Γ)) := j.elim radialW rc
  obtain ⟨e₀,he₀,_,hCore₀,_,_⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  have hCore := isCompact_actual_core_at_every_cusp_depth Γ C hInv hc e₀ e he₀ he hCore₀
  have hCompact : IsCompact (π '' W ∪ parabolicThinPart Γ e)ᶜ := by
    apply hCore.of_isClosed_subset (hW.union (isOpen_parabolicThinPart Γ e)).isClosed_compl
    intro q hq
    refine ⟨?_,fun h => hq (Or.inr h)⟩
    by_contra h
    exact hq (Or.inl ((image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv
      hgeo o ho hOne i).symm ▸ h))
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
  have hEmbed (c : ParabolicCuspClass Γ) : cuspClassRegionAt Γ d c ⊆ parabolicThinPart Γ d := by
    rw [parabolicThinPart_eq_cuspClassRegions]
    exact subset_iUnion _ c
  have hMono (c : ParabolicCuspClass Γ) :
      cuspClassRegionAt Γ d c ⊆ cuspClassRegionAt Γ (1/4) c := by
    rw [cuspClassRegionAt_representative,cuspClassRegionAt_representative]
    apply image_mono
    intro z hz
    exact hz.trans_le (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hDis : ∀ j ∈ (Finset.univ : Finset (Option (ParabolicCuspClass Γ))),
      ∀ j' ∈ (Finset.univ : Finset (Option (ParabolicCuspClass Γ))),
        j ≠ j' → Disjoint (O j) (O j') := by
    intro j _ j' _ hne
    cases j with
    | none =>
      cases j' with
      | none => exact False.elim (hne rfl)
      | some c => exact hDisjoint.mono_right (hEmbed c)
    | some c =>
      cases j' with
      | none => exact (hDisjoint.mono_right (hEmbed c)).symm
      | some c' => exact (cuspClassQuarterRegions_pairwiseDisjoint Γ
          (fun h => hne (congrArg some h))).mono (hMono c) (hMono c')
  obtain ⟨θ,χ,hθ,hθK,hθSmooth,hχ,hSq⟩ :=
    exists_actual_squared_end_partition Γ Finset.univ O K D radial A B
      (fun j _ => j.casesOn hV hcO) (fun j _ => j.casesOn hwK hcK)
      (fun j _ => j.casesOn hwKO hcKO) (fun j _ => j.casesOn hwDO hcDO) hDis
      (fun j _ => j.casesOn hwA hcA) (fun j _ => j.casesOn hwB hcB)
      (fun j _ => j.casesOn (neg_lt_neg hba) hcAB) (fun j _ => j.casesOn hwr hcr) hFiniteCompact
  refine ⟨θ,χ,k,hk,hθ,hθK,hθSmooth,?_,?_,?_,?_,hSq,hwOut,hwOff⟩
  · intro j
    exact ⟨(hχ j (Finset.mem_univ _)).1,(hχ j (Finset.mem_univ _)).2.1,
      (hχ j (Finset.mem_univ _)).2.2.1⟩
  · intro x hx
    have h := (hχ none (Finset.mem_univ _)).2.2.2.1 (π x) ⟨x,hx,rfl⟩
    change χ none (π x) = physicalEndExteriorCutoff _ _ (radialW (π x)) at h
    rwa [hwRead x hx] at h
  · intro c x hx
    have hOq : π x ∈ O (some c) := by
      change π x ∈ cuspClassRegionAt Γ d c
      rw [cuspClassRegionAt_representative]
      exact ⟨x,hx,rfl⟩
    have h := (hχ (some c) (Finset.mem_univ _)).2.2.2.1 (π x) hOq
    change χ (some c) (π x) = physicalEndExteriorCutoff _ _ (rc c (π x)) at h
    rwa [hcRead c x hx] at h
  · intro c q hq
    exact (hχ (some c) (Finset.mem_univ _)).2.2.2.2 q hq

end WP.V5.Spectral.SchulzeExact
