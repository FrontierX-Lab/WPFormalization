import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphParent
import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary

/-! The original parent area equals the sum of the same prescribed
child core areas. Disjoint interiors use the actual seam-word proof;
the omitted child frontiers are genuine lifted geodesic lines. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise ENNReal

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Stage1.NativeQuotient
open WP.V5.Spectral.QuotientConjugacyProof
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

private theorem volume_psl_image (g : PSL2) (s : Set ℍ) (hs : MeasurableSet s) :
    volume ((Homeomorph.smul g) '' s) = volume s := by
  have h : (Homeomorph.smul g) '' s = (fun z : ℍ => g⁻¹ • z) ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,Homeomorph.smul_apply,inv_smul_smul] using hy
    · intro hz
      exact ⟨g⁻¹ • z,hz,smul_inv_smul g z⟩
  rw [h,(WP.V5.RootedHolonomy.measurePreserving_psl g⁻¹).measure_preimage hs.nullMeasurableSet]

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)

local notation "V[" e "]" => D.edgeVertex e
local notation "C[" i "]" => coreDomain (ρ i).val.hom.range
local notation "K[" i "]" => BorderedWP.markedImage (ρ i)
local notation "J" => F.nativeAlgebra q
local notation "H" => GraphSeam.generated (F.nativeAlgebra q)

include F in
/-- Every piece frontier consists of a countable collection of named
lifted closed geodesics and has zero physical area. -/
theorem volume_original_core_frontier_zero_of_child_atlas (hAtlas : ChildCuffAtlas ρ)
    (i : Fin D.components) : volume (frontier C[i]) = 0 := by
  let F₀ (e : Fin r × Fin 2) (a : Deck (K[V[e]])) : Set ℍ :=
    (Homeomorph.smul (a : PSL2)) '' range (conjugateAxis (F.frame e.1 e.2))
  apply measure_mono_null (t := ⋃ e, ⋃ a, F₀ e a)
  · intro z hz
    obtain ⟨e,_,a,y,hy,rfl⟩ := original_frontier_point_of_child_atlas hAtlas i z hz
    exact mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨a,y,F.axis_exact e.1 e.2 ▸ hy,rfl⟩⟩
  apply measure_iUnion_null
  intro e
  apply measure_iUnion_null
  intro a
  have hAxisClosed : IsClosed (range (conjugateAxis (F.frame e.1 e.2))) :=
    (isometry_conjugateAxis (F.frame e.1 e.2)).isClosedEmbedding.isClosed_range
  change volume ((Homeomorph.smul (a : PSL2)) '' range (conjugateAxis (F.frame e.1 e.2))) = 0
  rw [volume_psl_image _ _ hAxisClosed.measurableSet]
  exact volume_conjugateAxis (F.frame e.1 e.2)

include F in
theorem volume_original_core_frontier_zero (hAtlas : ClassicalMarkedCuffBoundaryAtlas)
    (i : Fin D.components) : volume (frontier C[i]) = 0 :=
  F.volume_original_core_frontier_zero_of_child_atlas (fun c => hAtlas _ _ _ (ρ c)) i

private def openCoreDirichlet (i : Fin D.components) : Set ℍ :=
  interior C[i] ∩ dirichletDomain (K[i])

include F in
private theorem volume_openCoreDirichlet (hAtlas : ChildCuffAtlas ρ)
    (i : Fin D.components) : volume (openCoreDirichlet (ρ := ρ) i) = convexCoreArea (K[i]) := by
  have hB : MeasurableSet (frontier C[i] ∩ dirichletDomain (K[i])) :=
    isClosed_frontier.measurableSet.inter (measurable_dirichletDomain _)
  have hD : Disjoint (openCoreDirichlet (ρ := ρ) i) (frontier C[i] ∩ dirichletDomain (K[i])) :=
    disjoint_interior_frontier.mono inter_subset_left inter_subset_left
  have hDecomp : openCoreDirichlet (ρ := ρ) i ∪ (frontier C[i] ∩ dirichletDomain (K[i])) =
      C[i] ∩ dirichletDomain (K[i]) := by
    rw [openCoreDirichlet,← union_inter_distrib_right,← closure_eq_interior_union_frontier,(coreDomain_closed _).closure_eq]
  have hClosed : convexCoreArea (K[i]) = volume (C[i] ∩ dirichletDomain (K[i])) := by
    unfold convexCoreArea area
    rw [Measure.map_apply (measurable_projection _) (measurableSet_convexCoreRegion _),
      Measure.restrict_apply ((measurable_projection _) (measurableSet_convexCoreRegion _)),
      preimage_convexCoreRegion]
    rfl
  rw [hClosed,← hDecomp,measure_union hD hB,
    measure_mono_null inter_subset_left
      (F.volume_original_core_frontier_zero_of_child_atlas hAtlas i),add_zero]

/-- The native finite area formula on the same original parent. Each
open piece contributes its exact original quotient core area once. -/
theorem original_parent_area_eq_sum_prescribed_core_areas_of_child_atlas
    (Γ : SurfaceGroup) (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ p : Word J a b, p.eval = 1)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components) :
    area Γ univ = ∑ i, convexCoreArea (K[i]) := by
  classical
  let T (i : Fin D.components) : Set ℍ :=
    (Homeomorph.smul (q i)) '' openCoreDirichlet (ρ := ρ) i
  have hSource (i : Fin D.components) : MeasurableSet (openCoreDirichlet (ρ := ρ) i) :=
    isOpen_interior.measurableSet.inter (measurable_dirichletDomain _)
  have hMeas (i : Fin D.components) : MeasurableSet (T i) :=
    (Homeomorph.smul (q i)).measurableEmbedding.measurableSet_image.mpr (hSource i)
  have hRet {i j : Fin D.components} {p k : ℍ}
      (hp : p ∈ T i) (hk : k ∈ T j) (he : projection Γ p = projection Γ k) :
      i = j ∧ p = k := by
    obtain ⟨a,ha⟩ := (projection_eq_iff Γ p k).mp he
    have hi : p ∈ (F.nativeGeometry q).interior i := (image_mono inter_subset_left) hp
    have hj : k ∈ (F.nativeGeometry q).interior j := (image_mono inter_subset_left) hk
    have hReturn := ambient_interior_return (F.nativeGeometry q) hConnect
      (hDeck ▸ a.property) hi (ha.symm ▸ hj)
    have hij : i = j := hReturn.1.symm
    refine ⟨hij,?_⟩
    subst j
    obtain ⟨u,hu,rfl⟩ := hp
    obtain ⟨v,hv,rfl⟩ := hk
    obtain ⟨b,hb,hEq⟩ := hReturn.2
    have hMove : b • u = v := by
      apply (isometry_smul ℍ (q i)).injective
      change q i • (b • u) = q i • v
      have hh : (a : PSL2) • (q i • u) = q i • v := ha
      rw [← hEq] at hh
      change (q i * b * (q i)⁻¹) • (q i • u) = q i • v at hh
      simpa only [mul_smul,inv_smul_smul] using hh
    have hChild : projection (K[i]) u = projection (K[i]) v :=
      (projection_eq_iff _ _ _).mpr ⟨⟨b,hb⟩,hMove⟩
    exact congrArg (fun z : ℍ => q i • z) (dirichletDomain_injOn _ hu.2 hv.2 hChild)
  have hDisj : Pairwise fun i j => Disjoint (T i) (T j) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (hRet hi hj rfl).1
  have hInj : InjOn (projection Γ) (⋃ i, T i) := by
    intro z hz y hy h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact (hRet hi hj h).2
  have hExact : volume (⋃ i, T i) = ∑ i, convexCoreArea (K[i]) := by
    rw [measure_iUnion hDisj hMeas,tsum_fintype]
    apply Finset.sum_congr rfl
    intro i _
    exact (volume_psl_image (q i) _ (hSource i)).trans
      (F.volume_openCoreDirichlet hAtlas i)
  apply le_antisymm
  · apply original_area_univ_le_sum_convex_core_areas Γ (fun i => K[i]) q
    · intro i a ha
      rw [hDeck]
      exact Subgroup.subset_closure (Or.inl ⟨i,ha⟩)
    · intro z
      obtain ⟨i,a,y,hy,he⟩ := F.actual_prescribed_graph_core_cover_of_child_atlas q hAtlas root z
      exact ⟨i,⟨a.val,hDeck.symm ▸ a.property⟩,y,hy,he⟩
  · rw [← hExact,← native_area_image Γ (MeasurableSet.iUnion hMeas) hInj]
    exact measure_mono (subset_univ _)

theorem original_parent_area_eq_sum_prescribed_core_areas
    (Γ : SurfaceGroup) (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ p : Word J a b, p.eval = 1)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components) :
    area Γ univ = ∑ i, convexCoreArea (K[i]) :=
  F.original_parent_area_eq_sum_prescribed_core_areas_of_child_atlas q Γ hDeck hConnect
    (fun c => hAtlas _ _ _ (ρ c)) root

/-- The area formula for the original parent using the atlas of its prescribed children. -/
theorem original_parent_area_eq_sum_prescribed_core_areas_of_original_children
    (Γ : SurfaceGroup) (hDeck : Deck Γ = H)
    (hConnect : ∀ a b, ∃ p : Word J a b, p.eval = 1)
    (root : Fin D.components) :
    area Γ univ = ∑ i, convexCoreArea (K[i]) :=
  F.original_parent_area_eq_sum_prescribed_core_areas_of_child_atlas q Γ hDeck hConnect
    original_childCuffAtlas root

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
