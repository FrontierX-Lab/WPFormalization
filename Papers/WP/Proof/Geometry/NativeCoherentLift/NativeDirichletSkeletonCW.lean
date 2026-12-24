import Papers.WP.Proof.Geometry.ActualPairedChordOrder
import Papers.WP.Proof.Geometry.FiniteNativeGraphCW
import Papers.WP.Proof.Geometry.MixedBoundaryArcFibers
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletCyclicBoundary
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletFrontierPushout

/-! The original projected compact Dirichlet frontier is covered by its
literal closed sides. Open-side points have only the actual paired side
identification, and never project to an original vertex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "P" => orderedAffineVertex (nativeComparisonFamily F) (klein UpperHalfPlane.I) hCenter
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "ρ" => finRotate N
local notation "q" => projection (nativeSurfaceGroup Γ hTF)

def nativeDirichletArc (i : Fin N) (t : I) : ℍ := kleinSegment (v i) (v (ρ i)) t

@[simp] theorem nativeDirichletArc_zero (i : Fin N) : nativeDirichletArc F hModel hCenter i 0 = v i :=
  kleinSegment_zero _ _

@[simp] theorem nativeDirichletArc_one (i : Fin N) : nativeDirichletArc F hModel hCenter i 1 = v (ρ i) :=
  kleinSegment_one _ _

theorem continuous_nativeDirichletArc (i : Fin N) : Continuous (nativeDirichletArc F hModel hCenter i) :=
  (continuous_kleinSegment (v i)).comp (continuous_const.prodMk continuous_id)

theorem klein_nativeDirichletArc (i : Fin N) (t : I) :
    klein (nativeDirichletArc F hModel hCenter i t) = AffineMap.lineMap (P i) (P (ρ i)) (t : ℝ) := by
  rw [nativeDirichletArc, klein_kleinSegment, AffineMap.lineMap_apply_module,
    (nativeDirichletVertex_spec F hModel hCenter i).2, (nativeDirichletVertex_spec F hModel hCenter (ρ i)).2]

include hCompact in
theorem nativeDirichletArc_injective (i : Fin N) : Function.Injective (nativeDirichletArc F hModel hCenter i) := by
  intro t u he
  apply Subtype.ext
  apply AffineMap.lineMap_injective ℝ (orderedAffineVertex_adjacent_ne _ hCompact _ hCenter i)
  simpa only [klein_nativeDirichletArc] using congrArg klein he

theorem klein_nativeDirichletArc_mem_segment (i : Fin N) (t : I) :
    klein (nativeDirichletArc F hModel hCenter i t) ∈ segment ℝ (P i) (P (ρ i)) := by
  rw [segment_eq_image_lineMap]
  exact ⟨t, t.property, (klein_nativeDirichletArc F hModel hCenter i t).symm⟩

theorem klein_nativeDirichletArc_mem_openSegment (i : Fin N) (t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    klein (nativeDirichletArc F hModel hCenter i t) ∈ openSegment ℝ (P i) (P (ρ i)) := by
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, ⟨ht₀,ht₁⟩, (klein_nativeDirichletArc F hModel hCenter i t).symm⟩

theorem nativeDirichletArc_mem_contact (i : Fin N) (t : I) :
    nativeDirichletArc F hModel hCenter i t ∈ nativeDirichletContact (a i) := by
  have hSide : klein '' nativeDirichletContact (a i) = segment ℝ (P i) (P (ρ i)) :=
    (nativeDirichlet_faceLabel_image F hModel (cyclicTrueFaceEquiv _ hCompact _ hCenter i)).trans
      (cyclicTrueFace_spec _ hCompact _ hCenter i)
  exact klein_injective.mem_set_image.mp (hSide ▸
    klein_nativeDirichletArc_mem_segment F hModel hCenter i t)

include hCompact in
theorem nativeDirichletArc_mem_frontier (i : Fin N) (t : I) :
    (⟨nativeDirichletArc F hModel hCenter i t,
      (nativeDirichletArc_mem_contact F hModel hCompact hCenter i t).1⟩ : nativeClosedDirichlet Γ) ∈
        nativeDirichletFrontier Γ := by
  change klein (nativeDirichletArc F hModel hCenter i t) ∈ frontier (klein '' nativeClosedDirichlet Γ)
  rw [hModel]
  apply face_subset_frontier (nativeComparisonFamily F) (cyclicTrueFace _ hCompact _ hCenter i)
  rw [cyclicTrueFace_spec]
  exact klein_nativeDirichletArc_mem_segment F hModel hCenter i t

include hCompact in
theorem exists_nativeDirichletArc_of_mem_frontier (x : nativeDirichletFrontier Γ) :
    ∃ i : Fin N, ∃ t : I, nativeDirichletArc F hModel hCenter i t = x.val.val := by
  have hx : klein x.val.val ∈ frontier (affineRegion (nativeComparisonFamily F)) := hModel ▸ x.property
  rw [frontier_affineRegion_eq_mixed_chords _ hCompact _ hCenter] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  rw [segment_eq_image_lineMap] at hi
  obtain ⟨t,ht,he⟩ := hi
  refine ⟨i,⟨t,ht⟩,klein_injective ?_⟩
  exact (klein_nativeDirichletArc F hModel hCenter i ⟨t,ht⟩).trans he

def nativeDirichletProjectedArc (i : Fin N) (t : I) : OrbitSurface (nativeSurfaceGroup Γ hTF) :=
  q (nativeDirichletArc F hModel hCenter i t)

theorem continuous_nativeDirichletProjectedArc (i : Fin N) :
    Continuous (nativeDirichletProjectedArc hTF F hModel hCenter i) :=
  (continuous_projection _).comp (continuous_nativeDirichletArc F hModel hCenter i)

include hCompact in
theorem nativeDirichletProjectedArc_mem_skeleton (i : Fin N) (t : I) :
    nativeDirichletProjectedArc hTF F hModel hCenter i t ∈ nativeDirichletSkeleton Γ hTF :=
  ⟨⟨nativeDirichletArc F hModel hCenter i t, (nativeDirichletArc_mem_contact F hModel hCompact hCenter i t).1⟩,
    nativeDirichletArc_mem_frontier F hModel hCompact hCenter i t, rfl⟩

/-- The actual paired deck move sends the entire side onto the original
opposite side. Open real parameters stay strictly between the true endpoints. -/
theorem exists_nativeDirichletArc_opposite (i : Fin N) (t : I) :
    ∃ u : I, nativeDirichletArc F hModel hCenter (τ i) u = (a i)⁻¹ • nativeDirichletArc F hModel hCenter i t ∧
      (0 < (t : ℝ) → (t : ℝ) < 1 → 0 < (u : ℝ) ∧ (u : ℝ) < 1) := by
  have hm := nativeContact_inv_mapsTo (a i) (nativeDirichletArc_mem_contact F hModel hCompact hCenter i t)
  rw [← nativeDirichletCyclicLabel_opposite hTF F hModel hCompact hCenter i] at hm
  have hSide : klein '' nativeDirichletContact (a (τ i)) = segment ℝ (P (τ i)) (P (ρ (τ i))) :=
    (nativeDirichlet_faceLabel_image F hModel (cyclicTrueFaceEquiv _ hCompact _ hCenter (τ i))).trans
      (cyclicTrueFace_spec _ hCompact _ hCenter (τ i))
  have hx := hSide ▸ mem_image_of_mem klein hm
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨u,hu,he⟩ := hx
  have hArc : nativeDirichletArc F hModel hCenter (τ i) ⟨u,hu⟩ = (a i)⁻¹ • nativeDirichletArc F hModel hCenter i t :=
    klein_injective ((klein_nativeDirichletArc F hModel hCenter (τ i) ⟨u,hu⟩).trans
      (by simpa only [nativeDirichletCyclicLabel_opposite hTF F hModel hCompact hCenter i] using he))
  refine ⟨⟨u,hu⟩,hArc,fun ht₀ ht₁ => ⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩⟩
  · intro h
    have huz : (⟨u,hu⟩ : I) = 0 := Subtype.ext h.symm
    have hEnd := (nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter i).2
    rw [huz, nativeDirichletArc_zero, ← hEnd, ← nativeDirichletArc_one F hModel hCenter i] at hArc
    have ht := nativeDirichletArc_injective F hModel hCompact hCenter i ((MulAction.injective _ ) hArc)
    exact ht₁.ne (congrArg Subtype.val ht).symm
  · intro h
    have huo : (⟨u,hu⟩ : I) = 1 := Subtype.ext h
    have hEnd := (nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter i).1
    rw [huo, nativeDirichletArc_one, ← hEnd, ← nativeDirichletArc_zero F hModel hCenter i] at hArc
    have ht := nativeDirichletArc_injective F hModel hCompact hCenter i ((MulAction.injective _ ) hArc)
    exact ht₀.ne (congrArg Subtype.val ht)

end WP.V5.Stage1.CoherentLift

/-! The native compact Dirichlet skeleton is a finite graph. Its cells
are the projected true vertices and one actual arc for each true pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Topology.FiniteNativeGraph

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "P" => orderedAffineVertex (nativeComparisonFamily F) (klein UpperHalfPlane.I) hCenter
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "ρ" => finRotate N
local notation "q" => projection (nativeSurfaceGroup Γ hTF)
local notation "B" => nativeDirichletArc F hModel hCenter
local notation "A" => nativeDirichletProjectedArc hTF F hModel hCenter

abbrev NativeDirichletSkeletonVertex := range (q ∘ v)

abbrev NativeDirichletSkeletonEdge := {i : Fin N // i < τ i}

local notation "V" => NativeDirichletSkeletonVertex hTF F hModel hCenter
local notation "J" => NativeDirichletSkeletonEdge hTF F hModel hCompact hCenter

include hCompact in
private theorem nativeDirichletArc_ne_endpoint (i : Fin N) (t u : I) (hne : t ≠ u) :
    B i t ≠ B i u := (nativeDirichletArc_injective F hModel hCompact hCenter i).ne hne

include hCompact in
theorem openArc_ne_any_vertex (i k : Fin N) (t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) : B i t ≠ v k := by
  intro he
  have hpi := (orderedAffineVertex_extreme (nativeComparisonFamily F) _ hCenter i).1
  have hpnext := (orderedAffineVertex_extreme (nativeComparisonFamily F) _ hCenter (ρ i)).1
  have hpk := orderedAffineVertex_extreme (nativeComparisonFamily F) _ hCenter k
  have hSeg := klein_nativeDirichletArc_mem_segment F hModel hCenter i t
  rw [he, (nativeDirichletVertex_spec F hModel hCenter k).2] at hSeg
  have hpt := (mem_extremePoints_iff_forall_segment.mp hpk).2 (P i) hpi (P (ρ i)) hpnext hSeg
  have hprev : t ≠ 0 := fun h => ht₀.ne' (congrArg Subtype.val h)
  have hnext : t ≠ 1 := fun h => ht₁.ne (congrArg Subtype.val h)
  rcases hpt with hpt | hpt
  · apply nativeDirichletArc_ne_endpoint F hModel hCompact hCenter i t 0 hprev
    rw [he, nativeDirichletArc_zero]
    exact klein_injective ((nativeDirichletVertex_spec F hModel hCenter k).2.trans
      (hpt.symm.trans (nativeDirichletVertex_spec F hModel hCenter i).2.symm))
  · apply nativeDirichletArc_ne_endpoint F hModel hCompact hCenter i t 1 hnext
    rw [he, nativeDirichletArc_one]
    exact klein_injective ((nativeDirichletVertex_spec F hModel hCenter k).2.trans
      (hpt.symm.trans (nativeDirichletVertex_spec F hModel hCenter (ρ i)).2.symm))

include hCompact in
theorem openArc_eq_arc_indices {i j : Fin N} (t u : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (he : B i t = B j u) : i = j := by
  by_contra hne
  have hk := klein_nativeDirichletArc_mem_segment F hModel hCenter j u
  rw [← he] at hk
  have hx := mixed_distinct_cyclic_side_inter_endpoint (nativeComparisonFamily F)
    _ hCenter hCompact i j hne (klein (B i t))
    (klein_nativeDirichletArc_mem_segment F hModel hCenter i t) hk
  rcases hx with hx | hx
  · exact openArc_ne_any_vertex F hModel hCompact hCenter i i t ht₀ ht₁
      (klein_injective (hx.trans (nativeDirichletVertex_spec F hModel hCenter i).2.symm))
  · exact openArc_ne_any_vertex F hModel hCompact hCenter i (ρ i) t ht₀ ht₁
      (klein_injective (hx.trans (nativeDirichletVertex_spec F hModel hCenter (ρ i)).2.symm))

private theorem openArc_projected_fibre {i : Fin N} (t : I) (x : nativeClosedDirichlet Γ)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (h : A i t = q x.val) :
    B i t = x.val ∨ ∃ u : I, B (τ i) u = x.val ∧ 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
  let z : nativeClosedDirichlet Γ :=
    ⟨B i t,(nativeDirichletArc_mem_contact F hModel hCompact hCenter i t).1⟩
  have he := (nativeDirichlet_open_side_fibre hTF F hModel hCompact hCenter i z x
    (klein_nativeDirichletArc_mem_openSegment F hModel hCenter i t ht₀ ht₁)).mp h
  rcases he with he | he
  · exact Or.inl (congrArg Subtype.val he)
  · obtain ⟨u,hu,hOpen⟩ := exists_nativeDirichletArc_opposite hTF F hModel hCompact hCenter i t
    exact Or.inr ⟨u,hu.trans he.symm,hOpen ht₀ ht₁⟩

include hCompact in
/-- Open edges of the actual quotient meet no projected polygon vertex. -/
theorem openNativeDirichletProjectedArc_not_vertex (i : Fin N) (t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) : A i t ∉ range (q ∘ v) := by
  rintro ⟨k,he⟩
  let x : nativeClosedDirichlet Γ := ⟨v k,(nativeDirichletVertex_spec F hModel hCenter k).1⟩
  rcases openArc_projected_fibre hTF F hModel hCompact hCenter t x ht₀ ht₁ he.symm with he | he
  · exact openArc_ne_any_vertex F hModel hCompact hCenter i k t ht₀ ht₁ he
  · obtain ⟨u,hu,hu₀,hu₁⟩ := he
    exact openArc_ne_any_vertex F hModel hCompact hCenter (τ i) k u hu₀ hu₁ hu

private theorem nativeDirichletSkeletonEdge_fibre (i j : J) (s t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (h : A i.val s = A j.val t) :
    i = j ∧ s = t := by
  let x : nativeClosedDirichlet Γ :=
    ⟨B i.val s,(nativeDirichletArc_mem_contact F hModel hCompact hCenter i.val s).1⟩
  rcases openArc_projected_fibre hTF F hModel hCompact hCenter t x ht₀ ht₁ h.symm with he | he
  · have hji := openArc_eq_arc_indices F hModel hCompact hCenter t s ht₀ ht₁ he
    have hij : i = j := Subtype.ext hji.symm
    subst i
    exact ⟨rfl,(nativeDirichletArc_injective F hModel hCompact hCenter j.val he).symm⟩
  · obtain ⟨u,hu,hu₀,hu₁⟩ := he
    have hji := openArc_eq_arc_indices F hModel hCompact hCenter u s hu₀ hu₁ hu
    have hi := i.property
    have hInv := nativeDirichletCyclicPairing_involutive hTF F hModel hCompact hCenter j.val
    rw [← hji,hInv] at hi
    exact (not_lt_of_gt j.property hi).elim

private theorem nativeDirichletSkeletonEdge_cover :
    range ((↑) : V → OrbitSurface (nativeSurfaceGroup Γ hTF)) ∪ (⋃ i : J, range (A i.val)) =
      nativeDirichletSkeleton Γ hTF := by
  ext z
  constructor
  · rintro (⟨⟨w,k,rfl⟩,rfl⟩ | hz)
    · simpa only [nativeDirichletProjectedArc,nativeDirichletArc_zero,Function.comp_apply] using
        nativeDirichletProjectedArc_mem_skeleton hTF F hModel hCompact hCenter k 0
    · obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hz
      exact nativeDirichletProjectedArc_mem_skeleton hTF F hModel hCompact hCenter i.val t
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,t,he⟩ := exists_nativeDirichletArc_of_mem_frontier F hModel hCompact hCenter ⟨x,hx⟩
    have hP : A i t = q x.val := congrArg q he
    right
    by_cases hi : i < τ i
    · exact mem_iUnion.mpr ⟨⟨i,hi⟩,t,hP⟩
    · have hj : τ i < i := lt_of_le_of_ne (le_of_not_gt hi)
        (nativeDirichletCyclicPairing_ne hTF F hModel hCompact hCenter i)
      have hChosen : τ i < τ (τ i) := by
        rw [nativeDirichletCyclicPairing_involutive hTF F hModel hCompact hCenter i]
        exact hj
      let j : J := ⟨τ i,hChosen⟩
      obtain ⟨u,hu,_⟩ := exists_nativeDirichletArc_opposite hTF F hModel hCompact hCenter i t
      refine mem_iUnion.mpr ⟨j,u,?_⟩
      change q (B (τ i) u) = q x.val
      rw [hu,projection_smul]
      exact hP

include hCompact in
/-- The original projection with values in the exact original skeleton. -/
def nativeDirichletSkeletonArc (i : Fin N) (t : I) : nativeDirichletSkeleton Γ hTF :=
  ⟨A i t,nativeDirichletProjectedArc_mem_skeleton hTF F hModel hCompact hCenter i t⟩

include hCompact in
/-- An actual projected vertex with its original skeleton membership. -/
def nativeDirichletSkeletonVertexPoint (x : V) : nativeDirichletSkeleton Γ hTF :=
  ⟨x.val,by
    obtain ⟨i,hi⟩ := x.property
    rw [← hi]
    simpa only [nativeDirichletProjectedArc,nativeDirichletArc_zero,Function.comp_apply] using
      nativeDirichletProjectedArc_mem_skeleton hTF F hModel hCompact hCenter i 0⟩

local notation "BS" => nativeDirichletSkeletonArc hTF F hModel hCompact hCenter
local notation "VS" => nativeDirichletSkeletonVertexPoint hTF F hModel hCompact hCenter

@[simp] theorem nativeDirichletSkeletonArc_zero (i : Fin N) :
    BS i 0 = VS ⟨q (v i),i,rfl⟩ :=
  Subtype.ext (congrArg q (nativeDirichletArc_zero F hModel hCenter i))

@[simp] theorem nativeDirichletSkeletonArc_one (i : Fin N) :
    BS i 1 = VS ⟨q (v (ρ i)),ρ i,rfl⟩ :=
  Subtype.ext (congrArg q (nativeDirichletArc_one F hModel hCenter i))

private theorem skeletonVertexPoint_injective : Function.Injective VS :=
  fun _ _ h => Subtype.ext (congrArg
    (fun z : nativeDirichletSkeleton Γ hTF => z.val) h)

private theorem continuous_skeletonArc (j : J) : Continuous (BS j.val) :=
  (continuous_nativeDirichletProjectedArc hTF F hModel hCenter j.val).subtype_mk _

private theorem skeletonArc_ends (j : J) : BS j.val 0 ∈ range VS ∧ BS j.val 1 ∈ range VS :=
  ⟨⟨⟨q (v j.val),j.val,rfl⟩,(nativeDirichletSkeletonArc_zero hTF F hModel hCompact hCenter j.val).symm⟩,
    ⟨⟨q (v (ρ j.val)),ρ j.val,rfl⟩,(nativeDirichletSkeletonArc_one hTF F hModel hCompact hCenter j.val).symm⟩⟩

private theorem skeletonArc_fibre (i j : J) (s t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (h : BS i.val s = BS j.val t) :
    i = j ∧ s = t :=
  nativeDirichletSkeletonEdge_fibre hTF F hModel hCompact hCenter i j s t ht₀ ht₁ (congrArg Subtype.val h)

private theorem skeletonArc_no_vertex (j : J) (t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) : BS j.val t ∉ range VS := by
  rintro ⟨x,hx⟩
  apply openNativeDirichletProjectedArc_not_vertex hTF F hModel hCompact hCenter j.val t ht₀ ht₁
  change A j.val t ∈ range (q ∘ v)
  have he : x.val = A j.val t :=
    congrArg (fun z : nativeDirichletSkeleton Γ hTF => z.val) hx
  exact he ▸ x.property

private theorem skeletonArc_cover : range VS ∪ (⋃ j : J, range (BS j.val)) = univ := by
  apply eq_univ_of_forall
  intro z
  have hz := z.property
  have hz := (Set.ext_iff.mp (nativeDirichletSkeletonEdge_cover hTF F hModel hCompact hCenter)
    z.val).mpr hz
  rcases hz with ⟨b,hb⟩ | hz
  · exact Or.inl ⟨b,Subtype.ext hb⟩
  · obtain ⟨j,t,ht⟩ := mem_iUnion.mp hz
    exact Or.inr (mem_iUnion.mpr ⟨j,t,Subtype.ext ht⟩)

local instance : T2Space (OrbitSurface (nativeSurfaceGroup Γ hTF)) :=
  WP.V5.Local.ConformalWitness.CompactTopology.native_t2Space (nativeSurfaceGroup Γ hTF)

/-- Exact finite graph on the existing native projected frontier. -/
def nativeDirichletSkeletonCW : CWComplex (univ : Set (nativeDirichletSkeleton Γ hTF)) :=
  finiteNativeGraphCW univ VS (fun j : J => BS j.val)
    (skeletonVertexPoint_injective hTF F hModel hCompact hCenter)
    (continuous_skeletonArc hTF F hModel hCompact hCenter)
    (skeletonArc_ends hTF F hModel hCompact hCenter)
    (skeletonArc_fibre hTF F hModel hCompact hCenter)
    (skeletonArc_no_vertex hTF F hModel hCompact hCenter)
    (skeletonArc_cover hTF F hModel hCompact hCenter)

theorem nativeDirichletSkeletonCW_edge (j : J) (t : I) :
    (nativeDirichletSkeletonCW hTF F hModel hCompact hCenter).map 1 j ![2 * (t : ℝ) - 1] = BS j.val t := by
  change nativeEdge (fun k : J => BS k.val) j _ = _
  exact nativeEdge_affine _ j t

theorem nativeDirichletSkeletonCW_vertex (x : V) :
    (nativeDirichletSkeletonCW hTF F hModel hCompact hCenter).map 0 x ![] = VS x := rfl

theorem nativeDirichletSkeletonCW_finite :
    let _ : CWComplex (univ : Set (nativeDirichletSkeleton Γ hTF)) :=
      nativeDirichletSkeletonCW hTF F hModel hCompact hCenter
    RelCWComplex.Finite (univ : Set (nativeDirichletSkeleton Γ hTF)) :=
  finiteNativeGraphCW_finite univ VS (fun j : J => BS j.val)
    (skeletonVertexPoint_injective hTF F hModel hCompact hCenter)
    (continuous_skeletonArc hTF F hModel hCompact hCenter)
    (skeletonArc_ends hTF F hModel hCompact hCenter)
    (skeletonArc_fibre hTF F hModel hCompact hCenter)
    (skeletonArc_no_vertex hTF F hModel hCompact hCenter)
    (skeletonArc_cover hTF F hModel hCompact hCenter)

end WP.V5.Stage1.CoherentLift

/-! The entire original upstairs frontier has its unpaired finite native
arc complex. The original attachment map then factors through this graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Topology.FiniteNativeGraph

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ]
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "ρ" => finRotate N
local notation "B" => nativeDirichletArc F hModel hCenter

/-- The actual closed arc with values in the actual closed polygon. -/
def nativeDirichletClosedCellArc (i : Fin N) (t : I) : nativeClosedDirichlet Γ :=
  ⟨B i t,(nativeDirichletArc_mem_contact F hModel hCompact hCenter i t).1⟩

def nativeDirichletClosedCellVertex (i : Fin N) : nativeClosedDirichlet Γ :=
  ⟨v i,(nativeDirichletVertex_spec F hModel hCenter i).1⟩

local notation "K" => nativeDirichletClosedCellArc F hModel hCompact hCenter
local notation "w" => nativeDirichletClosedCellVertex F hModel hCenter

@[simp] theorem nativeDirichletClosedCellArc_zero (i : Fin N) : K i 0 = w i :=
  Subtype.ext (nativeDirichletArc_zero F hModel hCenter i)

@[simp] theorem nativeDirichletClosedCellArc_one (i : Fin N) : K i 1 = w (ρ i) :=
  Subtype.ext (nativeDirichletArc_one F hModel hCenter i)

private theorem nativeDirichletClosedCellVertex_injective : Function.Injective w := by
  intro i j he
  have hv := congrArg (fun z : nativeClosedDirichlet Γ => klein z.val) he
  change klein (v i) = klein (v j) at hv
  rw [(nativeDirichletVertex_spec F hModel hCenter i).2,
    (nativeDirichletVertex_spec F hModel hCenter j).2] at hv
  exact orderedAffineVertex_injective (nativeComparisonFamily F) _ hCenter hv

private theorem nativeDirichletClosedCellArc_fibre (i j : Fin N) (s t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (h : K i s = K j t) : i = j ∧ s = t := by
  have he := congrArg Subtype.val h
  have hji := openArc_eq_arc_indices F hModel hCompact hCenter t s ht₀ ht₁ he.symm
  subst i
  exact ⟨rfl,nativeDirichletArc_injective F hModel hCompact hCenter j he⟩

private theorem nativeDirichletClosedCellArc_no_vertex (j : Fin N) (t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) : K j t ∉ range w := by
  rintro ⟨i,he⟩
  exact openArc_ne_any_vertex F hModel hCompact hCenter j i t ht₀ ht₁ (congrArg Subtype.val he.symm)

include hCompact in
private theorem nativeDirichletClosedCellArc_cover :
    range w ∪ (⋃ i, range (K i)) = nativeDirichletFrontier Γ := by
  ext x
  constructor
  · rintro (⟨i,rfl⟩ | hx)
    · rw [← nativeDirichletClosedCellArc_zero F hModel hCompact hCenter i]
      exact nativeDirichletArc_mem_frontier F hModel hCompact hCenter i 0
    · obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hx
      exact nativeDirichletArc_mem_frontier F hModel hCompact hCenter i t
  · intro hx
    obtain ⟨i,t,he⟩ := exists_nativeDirichletArc_of_mem_frontier F hModel hCompact hCenter ⟨x,hx⟩
    exact Or.inr (mem_iUnion.mpr ⟨i,t,Subtype.ext he⟩)

/-- Restrict the original closed-cell side to the exact upstairs frontier. -/
def nativeDirichletFrontierArc (i : Fin N) (t : I) : nativeDirichletFrontier Γ :=
  ⟨K i t,nativeDirichletArc_mem_frontier F hModel hCompact hCenter i t⟩

def nativeDirichletFrontierVertex (i : Fin N) : nativeDirichletFrontier Γ :=
  ⟨w i,by
    rw [← nativeDirichletClosedCellArc_zero F hModel hCompact hCenter i]
    exact nativeDirichletArc_mem_frontier F hModel hCompact hCenter i 0⟩

local notation "AF" => nativeDirichletFrontierArc F hModel hCompact hCenter
local notation "VF" => nativeDirichletFrontierVertex F hModel hCompact hCenter

@[simp] theorem nativeDirichletFrontierArc_zero (i : Fin N) : AF i 0 = VF i :=
  Subtype.ext (nativeDirichletClosedCellArc_zero F hModel hCompact hCenter i)

@[simp] theorem nativeDirichletFrontierArc_one (i : Fin N) : AF i 1 = VF (ρ i) :=
  Subtype.ext (nativeDirichletClosedCellArc_one F hModel hCompact hCenter i)

private theorem frontierVertex_injective : Function.Injective VF :=
  fun _ _ h => nativeDirichletClosedCellVertex_injective F hModel hCenter (congrArg Subtype.val h)

private theorem continuous_frontierArc (i : Fin N) : Continuous (AF i) :=
  ((continuous_nativeDirichletArc F hModel hCenter i).subtype_mk _).subtype_mk _

private theorem frontierArc_ends (i : Fin N) : AF i 0 ∈ range VF ∧ AF i 1 ∈ range VF :=
  ⟨⟨i,(nativeDirichletFrontierArc_zero F hModel hCompact hCenter i).symm⟩,
    ⟨ρ i,(nativeDirichletFrontierArc_one F hModel hCompact hCenter i).symm⟩⟩

private theorem frontierArc_fibre (i j : Fin N) (s t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (h : AF i s = AF j t) : i = j ∧ s = t :=
  nativeDirichletClosedCellArc_fibre F hModel hCompact hCenter i j s t ht₀ ht₁ (congrArg Subtype.val h)

private theorem frontierArc_no_vertex (j : Fin N) (t : I)
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) : AF j t ∉ range VF := by
  rintro ⟨i,h⟩
  exact nativeDirichletClosedCellArc_no_vertex F hModel hCompact hCenter j t ht₀ ht₁
    ⟨i,congrArg Subtype.val h⟩

private theorem frontierArc_cover : range VF ∪ (⋃ i, range (AF i)) = univ := by
  apply eq_univ_of_forall
  intro z
  have hz : z.val ∈ nativeDirichletFrontier Γ := z.property
  have he := congrFun (congrArg Set.Mem (nativeDirichletClosedCellArc_cover F hModel hCompact hCenter)) z.val
  have hz := he.mpr hz
  rcases hz with ⟨i,hi⟩ | hz
  · exact Or.inl ⟨i,Subtype.ext hi⟩
  · obtain ⟨i,t,ht⟩ := mem_iUnion.mp hz
    exact Or.inr (mem_iUnion.mpr ⟨i,t,Subtype.ext ht⟩)

/-- The actual unpaired finite arc graph on the native frontier. -/
def nativeDirichletFrontierCW : CWComplex (univ : Set (nativeDirichletFrontier Γ)) :=
  finiteNativeGraphCW univ VF AF (frontierVertex_injective F hModel hCompact hCenter)
    (continuous_frontierArc F hModel hCompact hCenter)
    (frontierArc_ends F hModel hCompact hCenter)
    (frontierArc_fibre F hModel hCompact hCenter)
    (frontierArc_no_vertex F hModel hCompact hCenter)
    (frontierArc_cover F hModel hCompact hCenter)

theorem nativeDirichletFrontierCW_edge (i : Fin N) (t : I) :
    (nativeDirichletFrontierCW F hModel hCompact hCenter).map 1 i ![2 * (t : ℝ) - 1] = AF i t := by
  change nativeEdge AF i _ = _
  exact nativeEdge_affine AF i t

theorem nativeDirichletFrontierCW_vertex (i : Fin N) :
    (nativeDirichletFrontierCW F hModel hCompact hCenter).map 0 i ![] = VF i := rfl

theorem nativeDirichletFrontierCW_finite :
    let _ : CWComplex (univ : Set (nativeDirichletFrontier Γ)) :=
      nativeDirichletFrontierCW F hModel hCompact hCenter
    RelCWComplex.Finite (univ : Set (nativeDirichletFrontier Γ)) :=
  finiteNativeGraphCW_finite univ VF AF (frontierVertex_injective F hModel hCompact hCenter)
    (continuous_frontierArc F hModel hCompact hCenter)
    (frontierArc_ends F hModel hCompact hCenter)
    (frontierArc_fibre F hModel hCompact hCenter)
    (frontierArc_no_vertex F hModel hCompact hCenter)
    (frontierArc_cover F hModel hCompact hCenter)

end WP.V5.Stage1.CoherentLift
