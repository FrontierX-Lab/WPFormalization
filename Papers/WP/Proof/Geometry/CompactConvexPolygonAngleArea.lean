import Papers.WP.Proof.Geometry.CompactConvexPolygonFanArea
import Papers.WP.Proof.Geometry.ConvexPolygonFanAngles

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory InnerProductGeometry _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan

/-- The angle at this actual original vertex, using its own inverse-Klein differential. -/
def poincarePolygonAngle {n : ℕ} (p : Fin n → ℍ) (i : Fin n) : ℝ :=
  canonicalKleinAngle (p i) (klein (p ((finRotate n).symm i))) (klein (p (finRotate n i)))

/-- The usual real angle defect, not an Euler characteristic defined from cell counts. -/
def poincarePolygonDefect {n : ℕ} (p : Fin n → ℍ) : ℝ :=
  ((n : ℝ) - 2) * Real.pi - ∑ i, poincarePolygonAngle p i

lemma sum_vertexRootFan_defects {m : ℕ} (p : Fin (m + 3) → ℍ)
    (hp : StrictConvexCycle (fun i => klein (p i))) :
    (∑ i : Fin (m + 1), closedDiskTriangleDefect (p 0)
      (klein (p i.castSucc.succ)) (klein (p i.succ.succ))) = poincarePolygonDefect p := by
  let L : Fin (m + 3) → ℂ →ₗ[ℝ] ℂ := fun i => closedKleinTangentMap (p i)
  have hL (i) : Function.Injective (L i) := closedKleinTangentMap_injective (p i)
  have hangles := sum_mapped_fan_angles hp L hL
  rw [mappedPolygonAngleSum_eq_sum_cyclic] at hangles
  have hsum : (∑ i : Fin (m + 1),
    (canonicalKleinAngle (p 0) (klein (p i.castSucc.succ)) (klein (p i.succ.succ)) +
      canonicalKleinAngle (p i.castSucc.succ) (klein (p 0)) (klein (p i.succ.succ)) +
      canonicalKleinAngle (p i.succ.succ) (klein (p 0)) (klein (p i.castSucc.succ)))) =
      ∑ i, poincarePolygonAngle p i := by
    simpa only [mappedFanAngleA, mappedFanAngleB, mappedFanAngleC, mappedVertexAngle,
      poincarePolygonAngle, canonicalKleinAngle_eq, L] using hangles
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [closedDiskTriangleDefect, closedDiskVertexAngle_klein, poincarePolygonDefect,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hsum]
  push_cast
  ring

/-- Every actual finite strict polygon has its original Poincare area angle formula. -/
theorem volume_klein_polygon_eq_defect {n : ℕ} (p : Fin n → ℍ) (hn : 3 ≤ n)
    (hp : StrictConvexCycle (fun i => klein (p i))) :
    volume (klein ⁻¹' convexHull ℝ (range (fun i => klein (p i)))) =
      ENNReal.ofReal (poincarePolygonDefect p) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : n = m + 3 := by omega
  clear hm
  subst n
  rw [volume_preimage_convexHull_eq_sum_vertexRootFan p hp]
  simp_rw [volume_vertexRootFanTriangle p hp]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => vertexRootFanTriangle_defect_nonneg p hp i),
    sum_vertexRootFan_defects p hp]

theorem poincarePolygonDefect_nonneg {n : ℕ} (p : Fin n → ℍ) (hn : 3 ≤ n)
    (hp : StrictConvexCycle (fun i => klein (p i))) : 0 ≤ poincarePolygonDefect p := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : n = m + 3 := by omega
  clear hm
  subst n
  rw [← sum_vertexRootFan_defects p hp]
  exact Finset.sum_nonneg fun i _ => vertexRootFanTriangle_defect_nonneg p hp i

section Actual
variable (Γ : Subgroup SL(2, ℝ))
variable (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

/-- The actual ordered extreme vertex lifted into the SAME original K, not an auxiliary polygon. -/
def orderedFundamentalVertex (i : Fin (affineVertices f).card) : fundamentalDomain Γ C o :=
  (fundamentalKleinHomeomorph Γ C o f hmodel).symm
    ⟨orderedAffineVertex f (klein o) hcenter i,
      (orderedAffineVertex_extreme f (klein o) hcenter i).1⟩

@[simp] theorem klein_orderedFundamentalVertex (i : Fin (affineVertices f).card) :
    klein (orderedFundamentalVertex Γ C o f hmodel hcenter i) =
      orderedAffineVertex f (klein o) hcenter i :=
  fundamentalKleinHomeomorph_symm_coe Γ C o f hmodel _

include hcompact in
lemma orderedFundamentalVertex_hull :
    convexHull ℝ (range (fun i => klein (orderedFundamentalVertex Γ C o f hmodel hcenter i))) =
      klein '' fundamentalDomain Γ C o := by
  simp only [klein_orderedFundamentalVertex]
  rw [orderedAffineVertex_range, convexHull_affineVertices f hcompact, hmodel]

include hcompact in
lemma orderedFundamentalVertex_cycle :
    StrictConvexCycle (fun i => klein (orderedFundamentalVertex Γ C o f hmodel hcenter i)) := by
  simpa only [klein_orderedFundamentalVertex] using
    orderedAffineVertex_strictConvexCycle f hcompact (klein o) hcenter

include hcompact in
lemma orderedFundamentalVertex_hull_preimage :
    klein ⁻¹' convexHull ℝ
        (range (fun i => klein (orderedFundamentalVertex Γ C o f hmodel hcenter i))) =
      fundamentalDomain Γ C o := by
  rw [orderedFundamentalVertex_hull Γ C o f hcompact hmodel hcenter]
  exact Set.preimage_image_eq _ klein_injective

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

include hcompact in
/-- Pointwise at any already-produced actual configuration, with the original restricted measure. -/
theorem canonicalArea_polygon_at_model (hInv : Invariant Γ C) (hc : IsClosed C) :
    canonicalArea Γ C univ = ENNReal.ofReal (poincarePolygonDefect
      (fun i => (orderedFundamentalVertex Γ C o f hmodel hcenter i).val)) := by
  calc
    canonicalArea Γ C univ = volume (fundamentalDomain Γ C o) :=
      canonicalArea_eq_volume_fundamentalDomain Γ C o hInv hc
    _ = volume (klein ⁻¹' convexHull ℝ
        (range (fun i => klein (orderedFundamentalVertex Γ C o f hmodel hcenter i)))) :=
      congrArg volume (orderedFundamentalVertex_hull_preimage Γ C o f hcompact hmodel hcenter).symm
    _ = _ := volume_klein_polygon_eq_defect _
      (three_le_affineVertices f hcompact (klein o) hcenter)
      (orderedFundamentalVertex_cycle Γ C o f hcompact hmodel hcenter)

end Actual

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

/-- Ordinary original data construct the actual full extreme cycle, true-face bijection,
closed fan and ORIGINAL vertexwise Poincare angle formula on one same-o configuration. -/
theorem exists_actual_compact_convex_polygon_area_at_center
    (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (hQ : IsCompact (imageDomain Γ C)) :
    ∃ (G : Finset Γ) (P : Finset SL(2, ℝ)) (f : (G ⊕ P) → ℂ →ᴬ[ℝ] ℝ),
      ∃ (hcompact : IsCompact (affineRegion f))
        (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
        (hcenter : klein o ∈ interior (affineRegion f)),
        1 ∉ G ∧ fundamentalDomain Γ C o = C ∩ finiteDirichletRegion Γ o G ∧
        let p := fun i => (orderedFundamentalVertex Γ C o f hmodel hcenter i).val
        ∃ hn : 3 ≤ (affineVertices f).card,
          Function.Injective p ∧
          range (fun i => klein (p i)) =
            (klein '' fundamentalDomain Γ C o).extremePoints ℝ ∧
          StrictConvexCycle (fun i => klein (p i)) ∧
          (∀ i, (cyclicTrueFaceEquiv f hcompact (klein o) hcenter i).val =
            segment ℝ (klein (p i)) (klein (p (finRotate (affineVertices f).card i)))) ∧
          fundamentalDomain Γ C o = ⋃ i, closedPolygonFanTriangle p hn i ∧
          Pairwise (fun i j => AEDisjoint volume
            (closedPolygonFanTriangle p hn i) (closedPolygonFanTriangle p hn j)) ∧
          volume (fundamentalDomain Γ C o) = ∑ i, volume (closedPolygonFanTriangle p hn i) ∧
          canonicalArea Γ C univ = ENNReal.ofReal (poincarePolygonDefect p) ∧
          0 ≤ poincarePolygonDefect p ∧
          (canonicalArea Γ C univ).toReal = poincarePolygonDefect p ∧
          0 < canonicalArea Γ C univ ∧ canonicalArea Γ C univ < ⊤ := by
  obtain ⟨G, P, hG, hcut, f, hmodel, _⟩ :=
    exists_fundamental_affine_region Γ C o hInv hc hconv ho hgeo hQ
  have hcompact : IsCompact (affineRegion f) :=
    hmodel ▸ (fundamentalDomain_compact Γ C o hInv hQ).image continuous_klein
  have hcenter : klein o ∈ interior (affineRegion f) := by
    rw [← hmodel]
    change o ∈ klein ⁻¹' interior (klein '' fundamentalDomain Γ C o)
    rw [preimage_interior_klein_image]
    exact center_interior_fundamentalDomain Γ C o ho
  let p := fun i => (orderedFundamentalVertex Γ C o f hmodel hcenter i).val
  have hn := three_le_affineVertices f hcompact (klein o) hcenter
  have hp : StrictConvexCycle (fun i => klein (p i)) :=
    orderedFundamentalVertex_cycle Γ C o f hcompact hmodel hcenter
  have hpre := orderedFundamentalVertex_hull_preimage Γ C o f hcompact hmodel hcenter
  have ha := canonicalArea_polygon_at_model Γ C o f hcompact hmodel hcenter hInv hc
  have hd := poincarePolygonDefect_nonneg p hn hp
  refine ⟨G, P, f, hcompact, hmodel, hcenter, hG, hcut, hn, ?_, ?_, hp, ?_, ?_,
    closedPolygonFan_pairwise_aedisjoint p hn hp, ?_, ha, hd, ?_,
    canonicalArea_pos Γ C o hInv hc ho, canonicalArea_lt_top Γ C hInv hc hQ⟩
  · intro i j he
    apply orderedAffineVertex_injective f (klein o) hcenter
    simpa only [p, klein_orderedFundamentalVertex] using congrArg klein he
  · change range (fun i => klein (orderedFundamentalVertex Γ C o f hmodel hcenter i)) = _
    simp only [klein_orderedFundamentalVertex]
    rw [orderedAffineVertex_range, coe_affineVertices, hmodel]
  · intro i
    change (cyclicTrueFace f hcompact (klein o) hcenter i).val = _
    simpa only [p, klein_orderedFundamentalVertex] using
      cyclicTrueFace_spec f hcompact (klein o) hcenter i
  · exact hpre.symm.trans (preimage_convexHull_eq_closedPolygonFan p hn hp)
  · exact (congrArg volume hpre.symm).trans
      (volume_preimage_convexHull_eq_sum_closedPolygonFan p hn hp)
  · rw [ha, ENNReal.toReal_ofReal hd]

end WP.Geometry.HyperbolicModel.ConvexDomain
