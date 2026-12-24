import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInterior
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.UniformCuspSupport
import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Geometry.CuspClassLocalFiniteness

/-! The actual one-eighth parabolic truncation controls both global core fields. -/

noncomputable section

open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore

private theorem double_sinh_one_eighth_lt_one : 2 * Real.sinh (1 / 8) < 1 := by
  have hExp := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |(1 / 8 : ℝ)| ≤ 1 by norm_num))).2
  have hNeg := Real.add_one_le_exp (-(1 / 8 : ℝ))
  rw [Real.sinh_eq]
  linarith

/-- An original deep cusp has a real horocycle disjoint from all the
original open deep cusp tails. -/
private theorem cusp_has_truncation_point
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    {e : ℝ} (he : 0 < e) (hsmall : e < 1 / 4) (c : ParabolicCuspClass D) :
    ∃ p ∈ closure (cuspClassRegionAt D e c), p ∉ parabolicThinPart D e := by
  let γ := (cuspClassPrimitive D c).val
  let P := cuspClassFrame D c
  let q := cuspClassShift D c
  have h := frontier_cuspRegion D γ (cuspClassPrimitive D c).property P q
    (cuspClassFrame_form D c) (cuspClassShift_ne_zero D c) e he hsmall
  have hNF : (frontier (cuspClassRegionAt D e c)).Nonempty := by
    rw [cuspClassRegionAt_representative, h]
    exact range_nonempty _
  obtain ⟨p,hp⟩ := hNF
  refine ⟨p,frontier_subset_closure hp,?_⟩
  rw [parabolicThinPart_eq_cuspClassRegions]
  intro hP
  obtain ⟨d,hd⟩ := mem_iUnion.mp hP
  by_cases heq : c = d
  · subst d
    exact (disjoint_interior_frontier.le_bot
      ⟨(isOpen_cuspClassRegionAt D e c).interior_eq.symm ▸ hd,hp⟩)
  · exact (cuspClassClosedTails_pairwiseDisjoint D e he hsmall heq).le_bot
      ⟨frontier_subset_closure hp,subset_closure hd⟩

/-- Compactness of just the literal parabolic truncation proves both finite
core area and compactness of the original projected physical frontier. -/
theorem original_core_global_geometry_of_compact_truncation
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hnc : ¬ IsCyclic Γ) :
    letI := CoherentLift.lift_discrete Γ l
    letI := CoherentLift.lift_free Γ l
    IsCompact (imageDomain l.group (coreDomain Γ) \ parabolicThinPart l.group (1 / 8)) →
      OrbitSurface.area l.group (imageDomain l.group (coreDomain Γ)) ≠ ⊤ ∧
        IsCompact (OrbitSurface.projection l.group '' frontier (coreDomain Γ)) := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  intro hK
  let C := imageDomain l.group (coreDomain Γ)
  let T := parabolicThinPart l.group (1 / 8)
  have he : (0 : ℝ) < 1 / 8 := by norm_num
  have heq : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  have hClosed := original_core_contains_closed_cusp_tails Γ l hnc he
    double_sinh_one_eighth_lt_one
  have hT : T ⊆ C := by
    rw [show T = ⋃ c : ParabolicCuspClass l.group, cuspClassRegionAt l.group (1 / 8) c
      from parabolicThinPart_eq_cuspClassRegions l.group (1 / 8)]
    intro p hp
    obtain ⟨c,hc⟩ := mem_iUnion.mp hp
    exact hClosed c (subset_closure hc)
  have hFin : (univ : Set (ParabolicCuspClass l.group)).Finite := by
    apply (finite_deep_cusp_tails_meeting_compact l.group heq hK).subset
    intro c _
    obtain ⟨p,hp,hpT⟩ := cusp_has_truncation_point l.group he heq c
    exact ⟨p,hp,hClosed c hp,hpT⟩
  have hTarea : OrbitSurface.area l.group T < ⊤ := by
    rw [show T = ⋃ c ∈ (univ : Set (ParabolicCuspClass l.group)),
      cuspClassRegionAt l.group (1 / 8) c by
        simp only [mem_univ,iUnion_true,T,parabolicThinPart_eq_cuspClassRegions]]
    exact measure_biUnion_lt_top hFin (fun c _ => by
      rw [area_cuspClassRegionAt l.group (1 / 8) he heq.le c]
      exact ENNReal.ofReal_lt_top)
  have hCeq : C = (C \ T) ∪ T := by
    exact (sdiff_union_of_subset hT).symm
  constructor
  · change OrbitSurface.area l.group C ≠ ⊤
    rw [hCeq]
    exact ((measure_union_le (C \ T) T).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top,hTarea⟩)).ne
  · have hinv : Invariant l.group (coreDomain Γ) := core_invariant Γ l
    have hImage : OrbitSurface.projection l.group '' frontier (coreDomain Γ) = frontier C := by
      rw [←preimage_frontier l.group (coreDomain Γ) hinv]
      exact image_preimage_eq _ (OrbitSurface.projection_surjective l.group)
    rw [hImage]
    refine hK.of_isClosed_subset isClosed_frontier (fun p hp => ⟨?_,?_⟩)
    · exact (imageDomain_closed l.group (coreDomain Γ) hinv
        (coreDomain_closed Γ)).frontier_subset hp
    · intro hpT
      have hInt : T ⊆ interior C :=
        interior_maximal hT (isOpen_parabolicThinPart l.group _)
      exact disjoint_interior_frontier.le_bot ⟨hInt hpT,hp⟩

end WP.V5.Stage1.FGCore
