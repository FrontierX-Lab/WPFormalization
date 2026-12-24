import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalIdealAlternation
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalHullIdealDynamics
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.IdealHullAlternation

/-! The genuine signed-domain hulls have disjoint interiors even after any
ambient deck translation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel ConvexDomain WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.EuclideanConvexFan
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.ConformalWitness.AnchoredHull

private theorem klein_mem_interior_idealHull (W : Set ℍ)
    (hL : ∀ z ∈ W, ∃ L, ClusterHulls.IsLine L ∧ z ∈ L ∧ L ⊆ W) {p : ℍ}
    (hp : p ∈ interior (closedGeodesicHull W)) : klein p ∈ interior (closedIdealHull W) := by
  have hOpen := klein_chart_openEmbedding.isOpenMap _ (isOpen_interior (s := closedGeodesicHull W))
  have hSub : klein '' interior (closedGeodesicHull W) ⊆ closedIdealHull W := by
    apply (image_mono interior_subset).trans
    rw [klein_closedGeodesicHull_eq_ideal W hL]
    exact inter_subset_left
  exact interior_maximal hSub hOpen (mem_image_of_mem _ hp)

/-- Geometric separation of any two original disjoint domains applies to
all deck translates of their actual monodromy hulls upstairs. -/
theorem actual_original_core_interiors_disjoint_translated
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
    {U V : Set (OrbitSurface l.group)} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (x y : ℍ) (hx : OrbitSurface.projection l.group x ∈ U) (hy : OrbitSurface.projection l.group y ∈ V)
    (g : l.group) :
    Disjoint (interior (coreDomain (originalDomainPSLGroup Γ l U x)))
      ((fun p : ℍ => g • p) '' interior (coreDomain (originalDomainPSLGroup Γ l V y))) := by
  let K := l.group
  let W := originalAxialLines K U x 1
  let Z := originalAxialLines K V y g.val
  have hW : W = axialUnion (originalDomainPSLGroup Γ l U x) := originalAxialLines_one_eq_axialUnion Γ l U x
  have hZ : Z = (fun p : ℍ => g • p) '' axialUnion (originalDomainPSLGroup Γ l V y) := by
    rw [show Z = originalAxialLines K V y g.val from rfl, originalAxialLines_frame_eq_image,
      originalAxialLines_one_eq_axialUnion Γ l]
    rfl
  have hZW (p : ℍ) : p ∈ (fun q : ℍ => g • q) '' interior (coreDomain (originalDomainPSLGroup Γ l V y)) ↔
      p ∈ interior (closedGeodesicHull Z) := by
    rw [hZ]
    let A := axialUnion (originalDomainPSLGroup Γ l V y)
    let e : ℍ ≃ᵢ ℍ := IsometryEquiv.constSMul (g : SL(2, ℝ))
    change p ∈ e '' interior (closedGeodesicHull A) ↔ p ∈ interior (closedGeodesicHull (e '' A))
    rw [ClusterHulls.hull_interior_image e]
  have hE₁ : kleinIdealEndpoints W = closure (originalAccessibleIdealPoints K U x 1) :=
    originalAxialLines_idealClosure K U x 1
  have hE₂ : kleinIdealEndpoints Z = closure (originalAccessibleIdealPoints K V y g.val) :=
    originalAxialLines_idealClosure K V y g.val
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hW' : p ∈ interior (closedGeodesicHull W) := by rw [hW]; exact hp
  have hC := klein_mem_interior_idealHull W (originalAxialLines_isLineUnion K U x 1) hW'
  have hD := klein_mem_interior_idealHull Z (originalAxialLines_isLineUnion K V y g.val) ((hZW p).mp hq)
  have hFour := originalAxialLines_four_ideal_points Γ l U x hC
  rcases ideal_alternation_of_intersecting_hull_interiors W Z hC hD (klein_norm_lt_one p) hFour with h | h
  · obtain ⟨a, ha, b, hb, u, hu, v, hv, hAlt⟩ := h
    rw [hE₁] at ha hb
    rw [hE₂] at hu hv
    obtain ⟨a', ha', b', hb', u', hu', v', hv', hStrict⟩ := exists_ideal_alternation_of_closure ha hb hu hv hAlt
    exact (original_domains_no_accessible_ideal_alternation K hU hV hd x y hx hy 1 g ha' hb'
      (by simpa only [one_mul] using hu') (by simpa only [one_mul] using hv')) hStrict
  · obtain ⟨a, ha, b, hb, u, hu, v, hv, hAlt⟩ := h
    rw [hE₂] at ha hb
    rw [hE₁] at hu hv
    obtain ⟨a', ha', b', hb', u', hu', v', hv', hStrict⟩ := exists_ideal_alternation_of_closure ha hb hu hv hAlt
    exact (original_domains_no_accessible_ideal_alternation K hV hU hd.symm y x hy hx g.val g⁻¹ ha' hb'
      (by simpa only [Subgroup.coe_inv, mul_inv_cancel] using hu')
      (by simpa only [Subgroup.coe_inv, mul_inv_cancel] using hv')) hStrict

end WP.V5.Spectral.Classical
