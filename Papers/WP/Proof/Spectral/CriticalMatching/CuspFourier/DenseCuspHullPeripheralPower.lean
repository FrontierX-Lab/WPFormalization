import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.ProjectedClosedHull
import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.InclusionCharts
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses
import Mathlib.Data.Fintype.Pigeonhole

/-! An original cusp in the projected hull gives an actual nontrivial
parabolic monodromy in its original subgroup. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Stage1.CyclicFrontier

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance peripheralPowerLiftDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance peripheralPowerLiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

/-- A genuine parabolic horoball disjoint from the walls of the actual convex
hull can meet it only in its interior. Its same ambient cusp then has a
positive deck power in the domain's actual monodromy subgroup. This is
proved by compactness and local discreteness of the original fibre. -/
theorem actual_original_hull_parabolic_power_on_horoball
    (D : Set (OrbitSurface l.group)) (x : ℍ)
    (hFG : Subgroup.FG (originalDomainPSLGroup Γ l D x))
    (hNon : ¬ IsCyclic (originalDomainPSLGroup Γ l D x))
    (a : l.group) (ha : a ≠ 1) (hTrace : |Matrix.trace (a : SL(2, ℝ)).val| = 2)
    (δ : ℝ) (hδ : 0 < δ)
    (z : ℍ) (hz : z ∈ displacementRegion (a : SL(2, ℝ)) δ)
    (hzC : z ∈ CoreCover.coreDomain (originalDomainPSLGroup Γ l D x))
    (hAvoid : Disjoint (displacementRegion (a : SL(2, ℝ)) δ)
      (frontier (CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)))) :
    ∃ n : ℕ, 0 < n ∧ (a : SL(2, ℝ)) ^ n ∈ componentGroup l.group D x := by
  let G := originalDomainPSLGroup Γ l D x
  let H := componentGroup l.group D x
  let C := CoreCover.coreDomain G
  let V := displacementRegion (a : SL(2, ℝ)) δ
  let m := originalDomainCoherentLift Γ l D x
  let hH : H ≤ l.group := componentGroup_le l.group D x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H l.group hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H l.group hH
  let : DiscreteTopology G := DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology Γ) (originalDomainPSLGroup_le Γ l D x)
  let : IsCancelSMul G ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro b p hb
    let e := Subgroup.inclusion (originalDomainPSLGroup_le Γ l D x)
    apply Subgroup.inclusion_injective (originalDomainPSLGroup_le Γ l D x)
    rw [map_one]
    exact IsCancelSMul.eq_one_of_smul (by exact hb : e b • p = p)
  have hC : IsClosed C := CoreCover.coreDomain_closed G
  have hInv := FGCore.core_invariant G m
  obtain ⟨_, _, hArea, hFront⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry G m hFG hNon
  obtain ⟨P, s, hFrame⟩ := exists_signed_unipotent_frame (a : SL(2, ℝ)) hTrace
  have hs : s ≠ 0 := by
    intro h
    have hz' := cuspCoordinates_smul P (a : SL(2, ℝ)) s hFrame z
    rw [h, add_zero] at hz'
    have hMove := (cuspCoordinates P).injective
      (show cuspCoordinates P ((a : SL(2, ℝ)) • z) = cuspCoordinates P z from by simpa using hz')
    exact ha (IsCancelSMul.eq_one_of_smul (by exact hMove : a • z = z))
  have hV : IsPreconnected V := parabolic_displacement_preconnected P (a : SL(2, ℝ)) s δ hs hδ hFrame
  have hSub : V ⊆ interior C := by
    have hCover : V ⊆ interior C ∪ Cᶜ := by
      rw [← hC.isOpen_compl.interior_eq, ← compl_frontier_eq_union_interior]
      exact fun _ hp hF => Set.disjoint_left.mp hAvoid hp hF
    exact (hV.subset_or_subset isOpen_interior hC.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hCover).resolve_right (fun h => h hz hzC)
  have hStay (p : ℍ) (hp : p ∈ V) : a • p ∈ V := by
    change dist ((a : SL(2, ℝ)) • p) ((a : SL(2, ℝ)) • ((a : SL(2, ℝ)) • p)) < 2 * δ
    rw [(isometry_smul ℍ (a : SL(2, ℝ))).dist_eq]
    exact hp
  have hPow (i : ℕ) : (a ^ i) • z ∈ C := by
    apply interior_subset
    apply hSub
    induction i with
    | zero => simpa using hz
    | succ i ih => rw [pow_succ', mul_smul]; exact hStay _ ih
  let f := SubgroupLoops.inclusion H l.group hH
  let S := imageDomain H C ∩ f ⁻¹' {OrbitSurface.projection l.group z}
  have hKC : IsClosed (imageDomain H C) := imageDomain_closed H C hInv hC
  have hKFront : IsCompact (frontier (imageDomain H C)) := by
    rw [← WP.V5.Stage1.CompactCoreBoundary.projected_frontier_eq H C hInv]
    exact hFront
  have hS : IsCompact S := original_finite_area_subset_compact_over_ambient H l.group hH
    (imageDomain H C) hKC hKFront hArea _ isCompact_singleton
  have hImage : f '' S ⊆ {OrbitSurface.projection l.group z} :=
    fun _ ⟨p, hp, he⟩ => he ▸ hp.2
  let : DiscreteTopology S := ((inclusion_isLocalHomeomorph H l.group hH).isLocalHomeomorphOn
    |>.mono (subset_univ S) |>.isDiscrete_of_image ((Set.finite_singleton _).isDiscrete.mono hImage)).1
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : Finite S := Finite.of_finite_univ isCompact_univ.finite_of_discrete
  let χ (i : ℕ) : S := ⟨OrbitSurface.projection H ((a ^ i) • z),
    mem_image_of_mem _ (hPow i), by
      change OrbitSurface.projection l.group ((a ^ i) • z) = OrbitSurface.projection l.group z
      exact OrbitSurface.projection_smul l.group (a ^ i) z⟩
  have hCollision (i j : ℕ) (hij : i < j) (he : χ i = χ j) :
      ∃ n : ℕ, 0 < n ∧ (a : SL(2, ℝ)) ^ n ∈ H := by
    have heq : OrbitSurface.projection H ((a ^ i) • z) =
        OrbitSurface.projection H ((a ^ j) • z) := congrArg Subtype.val he
    obtain ⟨c, hc⟩ := (OrbitSurface.projection_eq_iff H _ _).mp heq
    let c₀ : l.group := ⟨c.val, hH c.property⟩
    have hAct : (a ^ (j - i)) • ((a ^ i) • z) = (a ^ j) • z := by
      rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hij.le]
    have hSame : c₀ = a ^ (j - i) :=
      IsCancelSMul.right_cancel _ _ ((a ^ i) • z) (hc.trans hAct.symm)
    have hVal : c.val = (a : SL(2, ℝ)) ^ (j - i) := by
      exact (congrArg Subtype.val hSame).trans (Subgroup.coe_pow l.group a _)
    exact ⟨j - i, Nat.sub_pos_of_lt hij, hVal ▸ c.property⟩
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite χ
  rcases lt_or_gt_of_ne hne with h | h
  · exact hCollision i j h he
  · exact hCollision j i h he.symm

/-- Every genuine original cusp of the already identified actual marked cut
piece has an ambient conjugate of a positive parabolic deck power in the
same monodromy hull. No escaping-cusp or proper-fibre premise is needed. -/
theorem actual_original_cut_cusp_power_in_hull_monodromy
    (D : Set (OrbitSurface l.group)) (x : ℍ)
    (hFG : Subgroup.FG (originalDomainPSLGroup Γ l D x))
    (hNon : ¬ IsCyclic (originalDomainPSLGroup Γ l D x))
    (F : Finset (Classes.Primitive l.group)) (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (hHullCut : OrbitSurface.projection l.group '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x) =
      OrbitSurface.projection l.group '' pieceDomain l.group F z)
    (a : primitiveParabolics (pieceGroup l.group F z)) :
    ∃ (d : l.group) (n : ℕ), 0 < n ∧
      (d : SL(2, ℝ)) * (a.val : SL(2, ℝ)) ^ n * (d : SL(2, ℝ))⁻¹ ∈ componentGroup l.group D x := by
  let C := CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)
  let π := OrbitSurface.projection l.group
  let a₀ := promotePieceParabolic l.group F z hz a
  obtain ⟨B, hB, _⟩ := actual_original_projected_axes_hull_wall_catalogue Γ l D x hFG hNon
  obtain ⟨ε, hε, hGap⟩ := cut_uniform_displacement_gap l.group B
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδBound : 2 * δ < ε := by dsimp [δ]; linarith
  obtain ⟨p, hp, hpδ⟩ := exists_small_parabolic_displacement_in_convex
    (pieceGroup l.group F z) (cutComponent l.group F z) (pieceComponent_invariant l.group F z)
    (cutComponent_geodesicallyConvex l.group F z) z (mem_cutComponent l.group F z hz)
    a.val a.property.1 a.property.2.1 (2 * δ) (by positivity)
  have hpHull : π p ∈ π '' C := hHullCut.symm ▸
    mem_image_of_mem π (show p ∈ pieceDomain l.group F z from subset_closure hp)
  obtain ⟨q, hq, hqp⟩ := hpHull
  obtain ⟨d, hd⟩ := (OrbitSurface.projection_eq_iff l.group p q).mp hqp.symm
  let b := d * a₀.val * d⁻¹
  have hb : b ≠ 1 := by
    intro h
    apply a₀.property.1
    have he : d⁻¹ * b * d = a₀.val := by dsimp [b]; group
    rw [h, mul_one, inv_mul_cancel] at he
    exact he.symm
  have hConj : (b : SL(2, ℝ)) = (d : SL(2, ℝ)) * (a.val : SL(2, ℝ)) * (d : SL(2, ℝ))⁻¹ := rfl
  have hTrace : |Matrix.trace (b : SL(2, ℝ)).val| = 2 := by
    rw [hConj, show (d : SL(2, ℝ)) * (a.val : SL(2, ℝ)) * (d : SL(2, ℝ))⁻¹ =
      inFrame ((d : SL(2, ℝ))⁻¹) (a.val : SL(2, ℝ)) by simp [inFrame], trace_inFrame]
    exact a.property.2.1
  have hqδ : q ∈ displacementRegion (b : SL(2, ℝ)) δ := by
    rw [← hd]
    exact displacementRegion_conjugator (a.val : SL(2, ℝ)) (b : SL(2, ℝ))
      (d : SL(2, ℝ)) δ (Or.inl hConj) p hpδ
  have hAvoid : Disjoint (displacementRegion (b : SL(2, ℝ)) δ) (frontier C) := by
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    have hpπ : π w ∈ ⋃ c ∈ B, Classes.trace l.group c :=
      hB.symm ▸ mem_image_of_mem π hwF
    have hUp : w ∈ upstairsCut l.group B := by
      change π w ∈ cutTrace l.group B
      obtain ⟨c, hc⟩ := mem_iUnion.mp hpπ
      obtain ⟨hb, hmem⟩ := mem_iUnion.mp hc
      exact ⟨c, hb, hmem⟩
    have hw' : dist w ((b : SL(2, ℝ)) • w) < 2 * δ := hw
    exact (hGap w hUp b hb).not_gt (hw'.trans hδBound)
  obtain ⟨n, hn, hPow⟩ := actual_original_hull_parabolic_power_on_horoball Γ l D x hFG hNon
    b hb hTrace δ hδ q hqδ hq hAvoid
  refine ⟨d, n, hn, ?_⟩
  let e := MulAut.conj (d : SL(2, ℝ))
  have he : (b : SL(2, ℝ)) ^ n =
      (d : SL(2, ℝ)) * (a.val : SL(2, ℝ)) ^ n * (d : SL(2, ℝ))⁻¹ := by
    change (e (a.val : SL(2, ℝ))) ^ n = e ((a.val : SL(2, ℝ)) ^ n)
    exact (map_pow e _ _).symm
  exact he ▸ hPow

end WP.V5.Stage1.DenseCuspZero
