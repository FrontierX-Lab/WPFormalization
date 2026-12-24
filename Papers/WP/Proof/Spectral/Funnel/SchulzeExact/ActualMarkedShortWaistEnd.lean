import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSmallWaistFrontier
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualShortWallCompactComplement
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPinchingClass

/-! The actual marked Euler period is the primitive period of the attached
geometric end for every sufficiently small positive waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Stage1 WP.V5.Stage1.PantsGeneratingPair
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Spectral.FunnelEnergyProof
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CompactCoreBoundary
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

private theorem original_positive_marked_matrix (s : ℝ≥0) :
    ((originalWordEquiv s (markedUnitBlock true) : sourceGroup s) : SL(2, ℝ)) =
      generatingWord (2 * Real.cosh ((s : ℝ) / 4)) 1 := by
  rw [originalWordEquiv_val]
  let w := 2 * Real.cosh ((s : ℝ) / 4)
  change sourceHom w (markedUnitBlock true) = generatingWord w 1
  rw [markedUnitBlock,blockElement,map_mul,map_zpow,map_zpow]
  unfold sourceHom
  simp only [FreeGroup.lift_apply_of,sourceGenerator,Bool.false_eq_true,ite_true,ite_false,
    zpow_one,generatingWord,pow_one]

/-- The SAME positive original marked period used in the short-factor
kernel realizes an actual waist frontier, and its period is the written
waist length for every surface in one positive interval. -/
theorem exists_actual_marked_short_waist_wall :
    ∃ δ > (0 : ℝ), ∀ t : Waist, t.val < δ →
      let s : ℝ≥0 := ⟨t.val,t.property.le⟩
      let Γ := sourceGroup s
      let C := coreDomain (sourceParabolicAtWaist t.val t.property).val.group
      let γ := originalWordEquiv s (markedUnitBlock true)
      ∃ hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|,
        ∃ i : BoundaryWall C,
          range (hyperbolicAxis γ hγ) = i.val ∧
          (∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ) ∧
          translationLength (γ : SL(2, ℝ)) = t.val := by
  obtain ⟨δ,hδ,hFront⟩ := exists_literal_small_waist_actual_frontier
  refine ⟨δ,hδ,?_⟩
  intro t ht
  dsimp only
  let s : ℝ≥0 := ⟨t.val,t.property.le⟩
  let Γ := sourceGroup s
  let C := coreDomain (sourceParabolicAtWaist t.val t.property).val.group
  let γ := originalWordEquiv s (markedUnitBlock true)
  have hs : s ≠ 0 := fun h => t.property.ne' (congrArg Subtype.val h)
  have hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
    rw [originalWordEquiv_val]
    exact (markedUnitBlock_hyperbolic_iff s true).mpr hs
  have hγMat := original_positive_marked_matrix s
  let A := (γ : SL(2, ℝ))
  let a : PSL2 := QuotientGroup.mk A
  have ha (r : ℝ) : a • hyperbolicAxis A hγ r =
      hyperbolicAxis A hγ (r + translationLength A) :=
    hyperbolicAxis_translates A hγ r
  have hRange := axisSet_eq_range a (hyperbolicAxis A hγ) (isometry_hyperbolicAxis A hγ)
    (translationLength A) (translationLength_pos A hγ) ha
  have hWall : range (hyperbolicAxis A hγ) ⊆ frontier C := by
    rw [← hRange]
    change axisSet (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2) ⊆ frontier C
    rw [hγMat]
    exact hFront t ht
  let i : BoundaryWall C := ⟨range (hyperbolicAxis A hγ),conjugator A hγ,rfl,hWall⟩
  refine ⟨hγ,i,rfl,?_,?_⟩
  · intro g k hk he
    have h := congrArg (originalWordEquiv s).symm he
    rw [map_pow] at h
    exact (markedUnitBlock_noPower true) ((originalWordEquiv s).symm g) k hk
      (h.trans ((originalWordEquiv s).symm_apply_apply _))
  · rw [hγMat]
    exact actual_waist_length t.val t.property

/-- On the literal nearby source, the waist end and the two original cusp
caps exhaust the complement of an actual compact core. The same cyclic
measure supports the exact waist model cutoff. -/
theorem exists_measured_literal_short_waist_end :
    ∃ δ > (0 : ℝ), ∀ t : Waist, t.val < δ →
      let s : ℝ≥0 := ⟨t.val,t.property.le⟩
      let Γ := sourceGroup s
      letI : DiscreteTopology Γ := literalNormalSourceFamily.discrete s
      letI : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free s
      let C := coreDomain (sourceParabolicAtWaist t.val t.property).val.group
      let γ := originalWordEquiv s (markedUnitBlock true)
      let H := Subgroup.zpowers (γ : SL(2, ℝ))
      let hHG : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
      letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hHG
      letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hHG
      ∃ (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
        (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
        range (hyperbolicAxis γ hγ) = i.val ∧
        Nat.card (ParabolicCuspClass Γ) = 2 ∧
        let V := wallOutside C o ho i ∪ displacementRegion γ (1 / 4)
        IsOpen V ∧
        MeasurePreserving (SubgroupLoops.inclusion H Γ hHG)
          ((OrbitSurface.area H).restrict (OrbitSurface.projection H '' V))
          ((OrbitSurface.area Γ).restrict (OrbitSurface.projection Γ '' V)) ∧
        Disjoint (OrbitSurface.projection Γ '' V) (parabolicThinPart Γ (1 / 4)) ∧
        IsCompact ((OrbitSurface.projection Γ '' V) ∪ parabolicThinPart Γ (1 / 4))ᶜ := by
  obtain ⟨δ,hδ,hMark⟩ := exists_actual_marked_short_waist_wall
  refine ⟨min δ (1 / 2),lt_min hδ (by norm_num),?_⟩
  intro t hT
  dsimp only
  let s : ℝ≥0 := ⟨t.val,t.property.le⟩
  let Λ := sourceParabolicAtWaist t.val t.property
  let Γ := sourceGroup s
  let l := literalWaistLift t
  let C := coreDomain Λ.val.group
  let γ := originalWordEquiv s (markedUnitBlock true)
  let : IsCancelSMul (Deck Λ) ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two t.val t.property)
  let : DiscreteTopology (Deck Λ) := Λ.property.1
  let : DiscreteTopology Γ := literalNormalSourceFamily.discrete s
  let : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free s
  let hFG := sourceParabolicAtWaist_fg t.val t.property
  let hNC := sourceParabolicAtWaist_noncyclic t.val t.property
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Λ) l hFG hNC
  obtain ⟨o,ho⟩ := hGeo.1
  have hInv : Invariant Γ C := FGCore.core_invariant (Deck Λ) l
  have hc := coreDomain_closed Λ.val.group
  have hConv := coreDomain_convex Λ.val.group
  have hB := core_boundary_compact (Deck Λ) l hFG hNC
  have hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤ := hGeo.2.2.1
  have hTop := literal_positive_core_exact_topological_type t
  have hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1 := hTop.2.2.2.2.2
  obtain ⟨hγ,i,hi,hPrim,hLen⟩ := hMark t (hT.trans_le (min_le_left _ _))
  have hSmall : translationLength (γ : SL(2, ℝ)) < 1 / 2 :=
    hLen ▸ hT.trans_le (min_le_right _ _)
  have hCuspInside := (actual_parabolic_quarter_inside_short_wall_core Γ C hInv hc hConv
    hGeo.2.1 o ho hOne γ hγ i hi hSmall hB hArea).trans interior_subset
  have hMeasure := actual_extended_waist_end_measurePreserving Γ C hInv hc hConv hGeo.2.1 o ho
    hOne γ hγ hPrim i hi (1 / 4) le_rfl hCuspInside
  refine ⟨o,ho,i,hγ,hi,hTop.2.2.2.2.1,?_ ,hMeasure.1,hMeasure.2,?_⟩
  · exact (isOpen_wallOutside C o ho i).union (isOpen_displacementRegion γ (1 / 4))
  · exact actual_extended_waist_and_cusp_complement_compact Γ C hInv hc hConv hGeo.2.1 o ho
      hOne hB hArea γ i (1 / 4)

end WP.V5.Spectral.SchulzeExact
