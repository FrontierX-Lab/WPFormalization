import Papers.WP.Proof.Spectral.Classical.ActualMixedEndBottomEigenvalue
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Simplicity
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveClasses
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! Every exterior of a convex core with compact geodesic boundary is covered
by its finitely many separated actual outward Fermi periods. -/

noncomputable section
set_option autoImplicit false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CompactCoreBoundary WP.V5.Spectral.FunnelModes
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification Axial.CyclicCoordinates ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem outward_period_eq_wallOutside_image
    (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0) :
    let i : BoundaryWall C := ⟨range (conjugateAxis (conjugator γ hγ)), conjugator γ hγ, rfl, hAxis⟩
    actualOutwardFunnelRegion Γ γ hγ = OrbitSurface.projection Γ '' wallOutside C o ho i := by
  intro i
  let A := conjugator γ hγ
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let P := A * quarterTurn
  have hPAxis : range (conjugateAxis P) = i.val :=
    WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn A
  have hPpos : 0 < (P⁻¹ • o).re := by
    simpa only [P, mul_inv_rev, mul_smul] using quarterTurn_inv_positive (A⁻¹ • o) hSide
  have hS (x : ℍ) : x ∈ wallOutside C o ho i ↔ 0 < (E x).1 := by
    have hP (x : ℍ) : x ∈ wallOutside C o ho i ↔ (P⁻¹ • x).re < 0 :=
      (same_axis_positive_negative_iff P (wallFrame C o ho i)
        (hPAxis.trans (wallFrame_spec C o ho i).1.symm) o hPpos
        (wallFrame_spec C o ho i).2 x).symm
    rw [hP x]
    have h0 : quarterTurn⁻¹ 0 0 = 0 := by rw [quarterTurn_inv_val]; rfl
    have h1 : quarterTurn⁻¹ 1 1 = 0 := by rw [quarterTurn_inv_val]; rfl
    obtain ⟨he, hden⟩ := antidiagonal_re quarterTurn⁻¹ h0 h1 (A⁻¹ • x)
    rw [show P = A * quarterTurn from rfl, mul_inv_rev, mul_smul, he]
    rw [div_lt_iff₀ hden, zero_mul, neg_lt_zero]
    change 0 < (A⁻¹ • x).re ↔ 0 < (axialFermiChart (γ : SL(2, ℝ)) hγ x).1
    rw [axialFermiChart_formula]
    change 0 < (A⁻¹ • x).re ↔ 0 < Real.arsinh ((A⁻¹ • x).re / (A⁻¹ • x).im)
    have hRatio := div_pos_iff_of_pos_right (a := (A⁻¹ • x).re) (A⁻¹ • x).im_pos
    constructor
    · intro hx
      simpa only [Real.arsinh_zero] using Real.arsinh_strictMono (hRatio.mpr hx)
    · intro hx
      exact hRatio.mp (Real.arsinh_strictMono.lt_iff_lt.mp (by simpa only [Real.arsinh_zero] using hx))
  refine subset_antisymm ?_ ?_
  · rintro q ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨E.symm p, (hS _).mpr ?_, rfl⟩
    simpa only [Homeomorph.apply_symm_apply] using (show 0 < p.1 from hp.1)
  · rintro q ⟨z, hz, rfl⟩
    let n : ℤ := -⌊(E z).2⌋
    let y := (γ ^ n : Γ) • z
    have hy : E y = ((E z).1, (E z).2 + (n : ℝ)) := axialFermiChart_zpow _ hγ n z
    have hθ : (E z).2 + (n : ℝ) ∈ Ico (0 : ℝ) 1 := by
      dsimp only [n]
      rw [Int.cast_neg]
      exact ⟨by linarith [Int.floor_le (E z).2], by linarith [Int.lt_floor_add_one (E z).2]⟩
    refine ⟨y, ⟨E y, ?_, E.symm_apply_apply y⟩, OrbitSurface.projection_smul Γ (γ ^ n) z⟩
    rw [hy]
    exact ⟨(hS z).mp hz, hθ⟩

/-- The finite physical boundary catalogue enumerates all actual outward
periods, with no overlap and no extra exterior points. -/
theorem actual_outward_funnel_catalogue
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) :
    let Y := BoundaryPrimitiveClass Γ C
    Finite Y ∧ ∃ (γ : Y → Γ) (hγ : ∀ j, 2 < |Matrix.trace (γ j : SL(2, ℝ)).val|),
      (∀ j, ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ j) ∧
      (∀ j, range (conjugateAxis (conjugator (γ j) (hγ j))) ⊆ frontier C) ∧
      (∀ j, ((conjugator (γ j) (hγ j))⁻¹ • o).re < 0) ∧
      Pairwise (Disjoint on (fun j => actualOutwardFunnelRegion Γ (γ j) (hγ j))) ∧
      (⋃ j, actualOutwardFunnelRegion Γ (γ j) (hγ j)) = (imageDomain Γ C)ᶜ := by
  intro Y
  classical
  let : Finite (ConnectedComponents (boundary Γ C)) :=
    finite_boundary_components_of_boundaryCompact Γ C hInv hc hgeo hB
  have hFin : Finite Y := Finite.of_equiv _
    (boundaryComponentsEquivPrimitive_of_boundaryCompact Γ C hInv hc hgeo hB)
  refine ⟨hFin, ?_⟩
  have hProfile (j : Y) : ∃ (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      (∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ) ∧
      (range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C) ∧
      ((conjugator γ hγ)⁻¹ • o).re < 0 ∧
      OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) = Classes.trace Γ j.val := by
    let b := Classes.representative Γ j.val
    let δ := (deckEquiv Γ).symm b.deck
    have hDeck : b.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply b.deck).symm
    have hδ := representedAxis_hyperbolic Γ b δ hDeck
    have hProj : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator δ hδ)) =
        Classes.trace Γ j.val := (representedAxis_projected_trace_eq Γ b δ hδ hDeck).symm
    have hAxisδ : range (conjugateAxis (conjugator δ hδ)) ⊆ frontier C := by
      rw [← preimage_frontier Γ C hInv]
      intro z hz
      apply j.property
      rw [← hProj]
      exact mem_image_of_mem _ hz
    obtain ⟨γ, hγ, hOrientation, hSame, hSide⟩ := exists_outward_cuff_orientation Γ C o ho δ hδ hAxisδ
    have hPrimδ : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ := by
      intro η m hm he
      apply b.primitive (deckEquiv Γ η) m hm
      rw [← map_pow, he, ← hDeck]
    have hPrimγ : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ := by
      rcases hOrientation with he | he
      · exact he.symm ▸ hPrimδ
      · exact he.symm ▸ WP.Geometry.HyperbolicCusps.primitive_inverse δ hPrimδ
    exact ⟨γ, hγ, hPrimγ, hSame.symm ▸ hAxisδ, hSide, by rw [hSame, hProj]⟩
  choose γ hγ hPrim hAxis hSide hTrace using hProfile
  let wall (j : Y) : BoundaryWall C :=
    ⟨range (conjugateAxis (conjugator (γ j) (hγ j))), conjugator (γ j) (hγ j), rfl, hAxis j⟩
  have hW (j : Y) : actualOutwardFunnelRegion Γ (γ j) (hγ j) =
      OrbitSurface.projection Γ '' wallOutside C o ho (wall j) :=
    outward_period_eq_wallOutside_image Γ C o ho (γ j) (hγ j) (hAxis j) (hSide j)
  have hTrace' (j : Y) : OrbitSurface.projection Γ '' (wall j).val = Classes.trace Γ j.val := hTrace j
  refine ⟨γ, hγ, hPrim, hAxis, hSide, ?_, ?_⟩
  · intro j k hne
    change Disjoint (actualOutwardFunnelRegion Γ (γ j) (hγ j))
      (actualOutwardFunnelRegion Γ (γ k) (hγ k))
    rw [hW j, hW k, Set.disjoint_left]
    rintro q ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hEq.symm
    have haOut := (wallOutside_covariant Γ C hInv hconv o ho a (wall j) z).mpr hz
    change a • z ∈ _ at haOut
    rw [ha] at haOut
    have hWall : wallTranslate Γ C hInv a (wall j) = wall k := by
      by_contra hDifferent
      exact Set.disjoint_left.mp (wallOutside_pairwise_disjoint C hc hconv hgeo o ho hDifferent) haOut hw
    obtain ⟨z₀, hz₀⟩ : ((wall j).val).Nonempty := range_nonempty _
    have haMem : (a : SL(2, ℝ)) • z₀ ∈ (wall k).val := by
      rw [← hWall]
      exact ⟨z₀, hz₀, rfl⟩
    have hj : OrbitSurface.projection Γ z₀ ∈ Classes.trace Γ j.val := by
      rw [← hTrace' j]
      exact mem_image_of_mem _ hz₀
    have hk : OrbitSurface.projection Γ z₀ ∈ Classes.trace Γ k.val := by
      rw [← hTrace' k]
      exact ⟨_, haMem, OrbitSurface.projection_smul Γ a z₀⟩
    exact Set.disjoint_left.mp (boundary_class_traces_disjoint Γ C hInv hgeo j k hne) hj hk
  · apply subset_antisymm
    · rintro q hq
      obtain ⟨j, hq⟩ := mem_iUnion.mp hq
      rw [hW j] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      rw [mem_compl_iff, ← mem_preimage, preimage_imageDomain Γ C hInv]
      exact fun h => hz.not_ge (wall_inside_nonneg C hconv o ho (wall j) z h)
    · intro q hq
      obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
      have hz : z ∉ C := fun h => hq (mem_image_of_mem _ h)
      obtain ⟨w, hw⟩ := outside_covered_by_walls C hc hgeo o ho z hz
      obtain ⟨P, hP, hFront⟩ := w.property
      let p := conjugateAxis P 0
      have hp : p ∈ w.val := hP ▸ mem_range_self (0 : ℝ)
      have hpFront := hFront hp
      have hProj := mem_image_of_mem (OrbitSurface.projection Γ) hpFront
      rw [projected_frontier_eq Γ C hInv, ← boundaryClasses_union Γ C hInv hc hgeo hB] at hProj
      obtain ⟨c, hcB, hcP⟩ := mem_iUnion₂.mp hProj
      let j : Y := ⟨c, (mem_boundaryClasses Γ C hInv hc hgeo hB c).mp hcB⟩
      change OrbitSurface.projection Γ p ∈ Classes.trace Γ j.val at hcP
      rw [← hTrace' j] at hcP
      obtain ⟨r, hr, he⟩ := hcP
      obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ p r).mp he.symm
      have haP : r ∈ (wallTranslate Γ C hInv a w).val := ⟨p, hp, ha⟩
      have hWall : wallTranslate Γ C hInv a w = wall j := by
        by_contra hDifferent
        exact Set.disjoint_left.mp (boundaryWall_disjoint C hgeo _ _ hDifferent) haP hr
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      rw [hW]
      have haOut := (wallOutside_covariant Γ C hInv hconv o ho a w z).mpr hw
      rw [hWall] at haOut
      exact ⟨_, haOut, OrbitSurface.projection_smul Γ a z⟩

end WP.V5.Spectral.Classical
