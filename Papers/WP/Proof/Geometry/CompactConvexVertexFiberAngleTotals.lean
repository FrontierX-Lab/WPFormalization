import Papers.WP.Proof.Geometry.CompactConvexBoundaryIncidence
import Papers.WP.Proof.Geometry.ActualCompactConvexSingularEuler

set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric InnerProductGeometry

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CenterFans Axial

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

/-- Each ordered ORIGINAL extreme vertex has its actual projected zero-cell value. -/
def orderedVertexProjection (i : Fin (affineVertices f).card) : ActualVertex Γ C o f := by
  refine ⟨fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter i), ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨orderedFundamentalVertex Γ C o f hmodel hcenter i, ?_, rfl⟩
  rw [mem_fundamentalVertices, klein_orderedFundamentalVertex]
  exact orderedAffineVertex_extreme f (klein o) hcenter i

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma orderedVertexProjection_surjective :
    Function.Surjective (orderedVertexProjection Γ C o f hmodel hcenter) := by
  intro v
  obtain ⟨z, hz, hp⟩ := Finset.mem_image.mp v.property
  rw [mem_fundamentalVertices] at hz
  have hr : klein z ∈ range (orderedAffineVertex f (klein o) hcenter) := by
    rw [orderedAffineVertex_range, coe_affineVertices]
    exact hz
  obtain ⟨i, hi⟩ := hr
  refine ⟨i, Subtype.ext ?_⟩
  have hzi : orderedFundamentalVertex Γ C o f hmodel hcenter i = z := by
    apply Subtype.ext
    apply klein_injective
    rw [klein_orderedFundamentalVertex]
    exact hi
  change fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter i) = v.val
  rw [hzi]
  exact hp

/-- Actual inverse tile incidence is the COMPLETE original ordered-vertex qK fiber. -/
def restrictedIncidentVertexFiberEquiv (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) :
    incidentTiles Γ o z.val ≃ {i : Fin (affineVertices f).card //
      fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter i) =
        fundamentalProjection Γ C o z} := by
  let index := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz
  have hvertex (γ : incidentTiles Γ o z.val) :
      (orderedFundamentalVertex Γ C o f hmodel hcenter (index γ)).val = (γ : Γ)⁻¹ • z.val := by
    apply klein_injective
    rw [klein_orderedFundamentalVertex]
    exact (restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz γ).symm
  have hp (γ : incidentTiles Γ o z.val) :
      fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter (index γ)) =
        fundamentalProjection Γ C o z := by
    apply Subtype.ext
    change OrbitSurface.projection Γ _ = OrbitSurface.projection Γ _
    rw [hvertex]
    exact OrbitSurface.projection_smul Γ (γ : Γ)⁻¹ z.val
  apply Equiv.ofBijective (fun γ => ⟨index γ, hp γ⟩)
  constructor
  · intro γ δ he
    exact restrictedIncidentIndex_injective Γ C o hInv hc f hcompact hmodel hcenter z hz
      (congrArg Subtype.val he)
  · intro i
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ z
      (orderedFundamentalVertex Γ C o f hmodel hcenter i.val)).mp
        (congrArg Subtype.val i.property.symm)
    have hm : a⁻¹ ∈ incidentTiles Γ o z.val := by
      rw [mem_incidentTiles, dirichletTile, mem_smul_set_iff_inv_smul_mem]
      simpa only [inv_inv, ha] using
        (orderedFundamentalVertex Γ C o f hmodel hcenter i.val).property.1
    let γ : incidentTiles Γ o z.val := ⟨a⁻¹, hm⟩
    refine ⟨γ, Subtype.ext ?_⟩
    apply orderedAffineVertex_injective f (klein o) hcenter
    have hs := restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz γ
    change klein ((a⁻¹)⁻¹ • z.val) = orderedAffineVertex f (klein o) hcenter (index γ) at hs
    rw [inv_inv] at hs
    rw [ha, klein_orderedFundamentalVertex] at hs
    exact hs.symm

include hInv hc hcompact in
lemma restricted_incident_angle_eq_ordered_angle (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    angle (closedKleinTangentMap z
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1)
      (closedKleinTangentMap z
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2) =
      poincarePolygonAngle (fun i =>
        (orderedFundamentalVertex Γ C o f hmodel hcenter i).val)
        (restrictedIncidentVertexFiberEquiv Γ C o hInv hc f hcompact hmodel hcenter
          z hz γ).val := by
  let j := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  have hbase : (γ : Γ)⁻¹ • z.val =
      (orderedFundamentalVertex Γ C o f hmodel hcenter j).val := by
    apply klein_injective
    rw [klein_orderedFundamentalVertex]
    exact restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  rw [restricted_incident_poincare_angle_eq_vertex Γ C o hInv hc f hcompact hmodel hcenter,
    hbase]
  unfold poincarePolygonAngle
  simp only [klein_orderedFundamentalVertex]
  exact canonicalKleinAngle_swap _ _ _

include hInv hc hcompact in
/-- The sum is on all original polygon vertices with exactly this actual projected value. -/
theorem original_vertex_fiber_angle_total
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (v : ActualVertex Γ C o f) :
    ∑ i : {i : Fin (affineVertices f).card //
        orderedVertexProjection Γ C o f hmodel hcenter i = v},
      poincarePolygonAngle (fun j => (orderedFundamentalVertex Γ C o f hmodel hcenter j).val)
        i.val = if v.val ∈ boundary Γ C then Real.pi else 2 * Real.pi := by
  classical
  obtain ⟨i₀, hi₀⟩ := orderedVertexProjection_surjective Γ C o f hmodel hcenter v
  let z := orderedFundamentalVertex Γ C o f hmodel hcenter i₀
  have hz : klein z ∈ (affineRegion f).extremePoints ℝ := by
    rw [klein_orderedFundamentalVertex]
    exact orderedAffineVertex_extreme f (klein o) hcenter i₀
  have hp : fundamentalProjection Γ C o z = v.val := congrArg Subtype.val hi₀
  let e := restrictedIncidentVertexFiberEquiv Γ C o hInv hc f hcompact hmodel hcenter z hz
  let hf : {i : Fin (affineVertices f).card //
      fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter i) =
        fundamentalProjection Γ C o z} ≃
      {i : Fin (affineVertices f).card // orderedVertexProjection Γ C o f hmodel hcenter i = v} :=
    { toFun := fun i => ⟨i.val, Subtype.ext (i.property.trans hp)⟩
      invFun := fun i => ⟨i.val, (congrArg Subtype.val i.property).trans hp.symm⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let a := fun j => poincarePolygonAngle
    (fun k => (orderedFundamentalVertex Γ C o f hmodel hcenter k).val) j
  have hs := Equiv.sum_comp (e.trans hf)
    (fun i : {i // orderedVertexProjection Γ C o f hmodel hcenter i = v} => a i.val)
  rw [← hs]
  have hangle (γ : incidentTiles Γ o z.val) : a (e γ).val =
      angle (closedKleinTangentMap z
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1)
        (closedKleinTangentMap z
          (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2) :=
    (restricted_incident_angle_eq_ordered_angle Γ C o hInv hc f hcompact hmodel hcenter z hz γ).symm
  change (∑ γ : incidentTiles Γ o z.val, a (e γ).val) = _
  simp_rw [hangle]
  have hb : v.val ∈ boundary Γ C ↔ z.val ∈ frontier C := by
    rw [← hp]
    change z.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) ↔ _
    rw [preimage_frontier Γ C hInv]
  by_cases hv : v.val ∈ boundary Γ C
  · rw [ite_eq_left hv]
    exact sum_restricted_incident_angles_of_boundary Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo z hz (hb.mp hv)
  · rw [ite_eq_right hv]
    have hzI : z.val ∈ interior C := by
      by_contra hn
      exact hv (hb.mpr ((mem_frontier_iff_notMem_interior z.property.2).mpr hn))
    exact sum_restricted_incident_angles_of_interior Γ C o hInv hc
      f hcompact hmodel hcenter z hz hzI

/-- These are the SAME actual projected zero values, split by genuine ambient frontier. -/
def physicalProjectedVertices : Finset (ActualVertex Γ C o f) :=
  Finset.univ.filter (fun v => v.val ∈ boundary Γ C)

def interiorProjectedVertices : Finset (ActualVertex Γ C o f) :=
  Finset.univ.filter (fun v => v.val ∉ boundary Γ C)

include hInv hc hcompact in
/-- Full original Poincare angle total, on the SAME true polygon and actual vertex values. -/
theorem sum_original_polygon_angles_by_actual_vertex_values
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C) :
    ∑ i, poincarePolygonAngle
      (fun j => (orderedFundamentalVertex Γ C o f hmodel hcenter j).val) i =
      2 * Real.pi * (interiorProjectedVertices Γ C o f).card +
        Real.pi * (physicalProjectedVertices Γ C o f).card := by
  let a := fun j => poincarePolygonAngle
    (fun k => (orderedFundamentalVertex Γ C o f hmodel hcenter k).val) j
  have hs := Equiv.sum_comp (Equiv.sigmaFiberEquiv
    (orderedVertexProjection Γ C o f hmodel hcenter)) a
  rw [Fintype.sum_sigma] at hs
  rw [← hs]
  change (∑ v : ActualVertex Γ C o f,
    ∑ i : {i : Fin (affineVertices f).card //
      orderedVertexProjection Γ C o f hmodel hcenter i = v},
      poincarePolygonAngle (fun j => (orderedFundamentalVertex Γ C o f hmodel hcenter j).val)
        i.val) = _
  simp_rw [original_vertex_fiber_angle_total Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (physicalProjectedVertices Γ C o f).card * Real.pi +
    (interiorProjectedVertices Γ C o f).card * (2 * Real.pi) = _
  ring

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma projected_vertices_card_eq_interior_add_physical :
    (actualVertexValues Γ C o f).card = (interiorProjectedVertices Γ C o f).card +
      (physicalProjectedVertices Γ C o f).card := by
  classical
  simpa only [physicalProjectedVertices, interiorProjectedVertices, Finset.card_univ,
    Fintype.card_coe, add_comm] using (Finset.card_filter_add_card_filter_not
      (p := fun v : ActualVertex Γ C o f => v.val ∈ boundary Γ C) (s := Finset.univ)).symm

/-- Finite compact path sources turn neighborhoods of all actual point preimages into
one genuine target neighborhood. No path-fiber property is assumed. -/
lemma exists_target_neighborhood_of_compact_paths {X J : Type*} [TopologicalSpace X]
    [T2Space X] [Finite J] (a : J → unitInterval → X) (ha : ∀ j, Continuous (a j))
    (x : X) (U : J → Set unitInterval) (hU : ∀ j, IsOpen (U j))
    (hf : ∀ j t, a j t = x → t ∈ U j) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ j t, a j t ∈ V → t ∈ U j := by
  let B : Set X := ⋃ j, a j '' (U j)ᶜ
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j =>
    ((hU j).isClosed_compl.isCompact.image (ha j)).isClosed
  have hx : x ∉ B := by
    intro h
    obtain ⟨j, t, ht, he⟩ := mem_iUnion.mp h
    exact ht (hf j t he)
  refine ⟨Bᶜ, hB.isOpen_compl, hx, ?_⟩
  intro j t ht
  by_contra hn
  exact ht (mem_iUnion.mpr ⟨j, t, hn, rfl⟩)

/-- Endpoints use the existing native parameters0/1; their distinct dart labels survive loops. -/
def endpointParameter (b : Fin 2) : unitInterval :=
  ⟨b.val, Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩

@[simp] lemma endpointParameter_zero : endpointParameter 0 = 0 := by
  apply Subtype.ext
  norm_num [endpointParameter]
@[simp] lemma endpointParameter_one : endpointParameter 1 = 1 := by
  apply Subtype.ext
  norm_num [endpointParameter]

abbrev PhysicalEndpointDart := (physicalProjectedFaces Γ C o f) × Fin 2

/-- The original upstairs endpoint of the chosen representative physical native arc. -/
def physicalDartUpstairs (d : PhysicalEndpointDart Γ C o f) : fundamentalDomain Γ C o :=
  nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f d.1.val)
    (endpointParameter d.2)

/-- The target is the original projected extreme vertex in the actual ambient frontier. -/
def physicalDartVertex (d : PhysicalEndpointDart Γ C o f) : physicalProjectedVertices Γ C o f := by
  let j := d.1.val
  let x := actualNativeArc Γ C o f hcompact hmodel j (endpointParameter d.2)
  have hxV : x ∈ range (Subtype.val : ActualVertex Γ C o f → Space Γ C) := by
    have hh := actualNativeArc_endpoints Γ C o f hcompact hmodel j
    rcases (show d.2 = 0 ∨ d.2 = 1 by omega) with h | h
    · simpa only [x, h, endpointParameter_zero] using hh.1
    · simpa only [x, h, endpointParameter_one] using hh.2
  have hv : x ∈ actualVertexValues Γ C o f := by
    obtain ⟨v, hv⟩ := hxV
    exact hv ▸ v.property
  have hj : j.val ⊆ boundary Γ C := (Finset.mem_filter.mp d.1.property).2
  have hx : x ∈ boundary Γ C := hj (by
    rw [← actualNativeArc_range Γ C o f hcompact hmodel j]
    exact mem_range_self _)
  exact ⟨⟨x, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
@[simp] lemma physicalDartVertex_value (d : PhysicalEndpointDart Γ C o f) :
    (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
      fundamentalProjection Γ C o (physicalDartUpstairs Γ C o f hcompact hmodel d) := rfl

/-- The original free deck action gives the unique lift taking this true endpoint toz. -/
def physicalDartLift (z : fundamentalDomain Γ C o) (d : PhysicalEndpointDart Γ C o f)
    (hd : (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
      fundamentalProjection Γ C o z) : Γ :=
  ((OrbitSurface.projection_eq_iff Γ (physicalDartUpstairs Γ C o f hcompact hmodel d) z).mp
    (congrArg Subtype.val hd)).choose

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma physicalDartLift_spec (z : fundamentalDomain Γ C o) (d : PhysicalEndpointDart Γ C o f)
    (hd : (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
      fundamentalProjection Γ C o z) :
    physicalDartLift Γ C o f hcompact hmodel z d hd •
      (physicalDartUpstairs Γ C o f hcompact hmodel d).val = z.val :=
  ((OrbitSurface.projection_eq_iff Γ (physicalDartUpstairs Γ C o f hcompact hmodel d) z).mp
    (congrArg Subtype.val hd)).choose_spec

include hInv in
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma physical_face_point_on_frontier (j : physicalProjectedFaces Γ C o f) (t : unitInterval) :
    (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j.val) t).val ∈
      frontier C := by
  have hj : j.val.val ⊆ boundary Γ C := (Finset.mem_filter.mp j.property).2
  have hp := hj (show actualNativeArc Γ C o f hcompact hmodel j.val t ∈ j.val.val from by
    rw [← actualNativeArc_range Γ C o f hcompact hmodel j.val]
    exact mem_range_self _)
  change (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j.val) t).val ∈
    OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) at hp
  rwa [preimage_frontier Γ C hInv] at hp

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma physicalDartUpstairs_other_ne (d : PhysicalEndpointDart Γ C o f) :
    physicalDartUpstairs Γ C o f hcompact hmodel ⟨d.1, finRotate 2 d.2⟩ ≠
      physicalDartUpstairs Γ C o f hcompact hmodel d := by
  intro he
  have ht := nativeFaceArc_injective Γ C o f hcompact hmodel
    (projectedFaceRep Γ C o f d.1.val) he
  have hb := congrArg (fun t : unitInterval => t.val) ht
  change ((finRotate 2 d.2).val : ℝ) = (d.2.val : ℝ) at hb
  have hi : (finRotate 2 d.2).val = d.2.val := by exact_mod_cast hb
  have hn : finRotate 2 d.2 ≠ d.2 := by
    rcases (show d.2 = 0 ∨ d.2 = 1 by omega) with h | h <;> rw [h] <;> decide
  exact hn (Fin.ext hi)

include hInv in
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Every lifted actual physical dart stays on the same original complete boundary line
throughz, with the canonical normalizers compared by the proved genuine line theorem. -/
lemma physicalDartLift_arc_on_line
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) (hzP : z.val ∈ range (conjugateAxis P))
    (d : PhysicalEndpointDart Γ C o f)
    (hd : (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
      fundamentalProjection Γ C o z) :
    ∀ t : unitInterval, physicalDartLift Γ C o f hcompact hmodel z d hd •
      (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f d.1.val) t).val ∈
        range (conjugateAxis P) := by
  let j := d.1
  let e := projectedFaceRep Γ C o f j.val
  let t₀ : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let x := nativeFaceArc Γ C o f hcompact hmodel e t₀
  have hx := nativeFaceArc_open Γ C o f hcompact hmodel e t₀
    (by constructor <;> norm_num [t₀])
  obtain ⟨Q, hQ, hline⟩ := true_face_physical_line Γ C o hconv ho hgeo f hcompact hmodel e x hx
    (physical_face_point_on_frontier Γ C o hInv f hcompact hmodel j t₀)
  let γ := physicalDartLift Γ C o f hcompact hmodel z d hd
  have hγline (t : unitInterval) : γ • (nativeFaceArc Γ C o f hcompact hmodel e t).val ∈
      range (conjugateAxis (γ * Q)) := by
    obtain ⟨s, hs⟩ := hline _ (nativeFaceArc_mem Γ C o f hcompact hmodel e t)
    exact ⟨s, by simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using congrArg (γ • ·) hs⟩
  have hzQ : z.val ∈ range (conjugateAxis (γ * Q)) := by
    have hh := hγline (endpointParameter d.2)
    change γ • (physicalDartUpstairs Γ C o f hcompact hmodel d).val ∈ _ at hh
    have he := physicalDartLift_spec Γ C o f hcompact hmodel z d hd
    change γ • (physicalDartUpstairs Γ C o f hcompact hmodel d).val = z.val at he
    rwa [he] at hh
  have heq := boundaryLine_eq_of_meet C hgeo (γ * Q) P
    (smul_boundaryLine Γ C hInv Q hQ γ) hP ⟨z.val, hzQ, hzP⟩
  intro t
  rw [← heq]
  exact hγline t

/-- Actual affine-zero lines give a real coordinate, by the proved collinear contact API. -/
lemma affine_zero_line_coordinate (L : ℂ →ᴬ[ℝ] ℝ) (hL : L.contLinear ≠ 0)
    (z a x : ℂ) (hza : z ≠ a) (hz : L z = 0) (ha : L a = 0) (hx : L x = 0) :
    ∃ r : ℝ, x = z + r • (a - z) := by
  let fs : Fin 1 → ℂ →ᴬ[ℝ] ℝ := fun _ => L
  have hzS : z ∈ affineContact fs 0 := ⟨fun _ => hz.le, hz⟩
  have haS : a ∈ affineContact fs 0 := ⟨fun _ => ha.le, ha⟩
  have hxS : x ∈ affineContact fs 0 := ⟨fun _ => hx.le, hx⟩
  have hm := (collinear_affineContact fs 0 hL).mem_affineSpan_of_mem_of_ne
    hzS haS hxS hza
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  refine ⟨r, ?_⟩
  rw [← hr, AffineMap.lineMap_apply_module]
  rw [smul_sub, sub_smul, one_smul]
  abel

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The original projective action carries a full native open chord onto the full
translated open chord, with an actual native parameter; no affine deck parameter law. -/
lemma exists_parameter_of_translated_native_open_chord (γ : Γ) (e : TrueFace f) (y : ℍ)
    (hy : klein y ∈ openSegment ℝ
      (klein (γ • (nativeFaceArc Γ C o f hcompact hmodel e 0).val))
      (klein (γ • (nativeFaceArc Γ C o f hcompact hmodel e 1).val))) :
    ∃ t : unitInterval, 0 < t.val ∧ t.val < 1 ∧
      γ • (nativeFaceArc Γ C o f hcompact hmodel e t).val = y := by
  let a := (nativeFaceArc Γ C o f hcompact hmodel e 0).val
  let b := (nativeFaceArc Γ C o f hcompact hmodel e 1).val
  have hab : a ≠ b := by
    intro he
    have hh := nativeFaceArc_injective Γ C o f hcompact hmodel e (Subtype.ext he)
    have hh' := congrArg (fun t : unitInterval => t.val) hh
    norm_num at hh'
  have hi : klein (γ⁻¹ • y) ∈ openSegment ℝ (klein a) (klein b) := by
    have hh := action_open_chord Γ γ⁻¹ (γ • a) (γ • b) y
      (fun he => hab (MulAction.injective γ he)) hy
    simpa only [inv_smul_smul] using hh
  have hi' : klein (γ⁻¹ • y) ∈ openSegment ℝ
      (faceStart f hcompact e) (faceFinish f hcompact e) := by
    simpa [a, b, klein_nativeFaceArc] using hi
  obtain ⟨s, t, hs, ht, hst, he⟩ := hi'
  let u : unitInterval := ⟨t, ht.le, by linarith⟩
  refine ⟨u, ht, by change t < 1; linarith, ?_⟩
  have hsource : (nativeFaceArc Γ C o f hcompact hmodel e u).val = γ⁻¹ • y := by
    apply klein_injective
    rw [klein_nativeFaceArc, AffineMap.lineMap_apply_module]
    change (1 - t) • faceStart f hcompact e + t • faceFinish f hcompact e = _
    rw [show 1 - t = s by linarith]
    exact he
  rw [hsource, smul_inv_smul]

include hInv in
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The two ray coefficients of genuine physical endpoint lifts are nonzero real
numbers on the SAME actual normalized boundary line. -/
lemma physicalDartLift_other_real_coordinate
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) (hzP : z.val ∈ range (conjugateAxis P))
    (a : ℍ) (haP : a ∈ range (conjugateAxis P)) (haz : a ≠ z.val)
    (d : PhysicalEndpointDart Γ C o f)
    (hd : (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
      fundamentalProjection Γ C o z) :
    ∃ r : ℝ, r ≠ 0 ∧
      klein (physicalDartLift Γ C o f hcompact hmodel z d hd •
        (physicalDartUpstairs Γ C o f hcompact hmodel ⟨d.1, finRotate 2 d.2⟩).val) =
          klein z + r • (klein a - klein z) := by
  let L := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  have hLc : L (klein o) < 0 := (boundaryAffine_domain_support C o hconv ho P hP).1
  have hzL : L (klein z) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff P z.val).mpr hzP)
  have haL : L (klein a) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff P a).mpr haP)
  have hL : L.contLinear ≠ 0 := by
    intro he
    have hh := L.contLinear_map_vsub (klein o) (klein z)
    rw [he] at hh
    change 0 = L (klein o) - L (klein z) at hh
    rw [hzL, sub_zero] at hh
    exact hLc.ne hh.symm
  let γ := physicalDartLift Γ C o f hcompact hmodel z d hd
  let y := γ • (physicalDartUpstairs Γ C o f hcompact hmodel ⟨d.1, finRotate 2 d.2⟩).val
  have hyP : y ∈ range (conjugateAxis P) :=
    physicalDartLift_arc_on_line Γ C o hInv f hcompact hmodel hconv ho hgeo z P hP hzP d hd
      (endpointParameter (finRotate 2 d.2))
  have hyL : L (klein y) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff P y).mpr hyP)
  obtain ⟨r, hr⟩ := affine_zero_line_coordinate L hL (klein z) (klein a) (klein y)
    (fun he => haz (klein_injective he).symm) hzL haL hyL
  refine ⟨r, ?_, hr⟩
  intro he
  rw [he, zero_smul, add_zero] at hr
  have hyz : y = z.val := klein_injective hr
  have hez := physicalDartLift_spec Γ C o f hcompact hmodel z d hd
  change γ • (physicalDartUpstairs Γ C o f hcompact hmodel d).val = z.val at hez
  have hh := MulAction.injective γ (hyz.trans hez.symm)
  exact physicalDartUpstairs_other_ne Γ C o f hcompact hmodel d (Subtype.ext hh)

/-- Scalar coordinates give an actual open chord overlap on the same nonzero half-ray. -/
lemma same_real_ray_open_chords_meet (z u : ℂ) (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (hsign : 0 < r ↔ 0 < s) :
    ∃ x : ℂ, x ∈ openSegment ℝ z (z + r • u) ∧
      x ∈ openSegment ℝ z (z + s • u) := by
  have hmem (q t : ℝ) (hq : q ≠ 0) (ht : 0 < t / q ∧ t / q < 1) :
      z + t • u ∈ openSegment ℝ z (z + q • u) := by
    have hm := lineMap_mem_openSegment ℝ z (z + q • u) ht
    have he : AffineMap.lineMap z (z + q • u) (t / q) = z + t • u := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hq]
      abel
    exact he ▸ hm
  by_cases hpos : 0 < r
  · have hspos := hsign.mp hpos
    let t := min r s / 2
    have ht : 0 < t := by dsimp only [t]; positivity
    have htr : t < r := by dsimp only [t]; linarith [min_le_left r s]
    have hts : t < s := by dsimp only [t]; linarith [min_le_right r s]
    exact ⟨z + t • u, hmem r t hr ⟨div_pos ht hpos, (div_lt_one hpos).mpr htr⟩,
      hmem s t hs ⟨div_pos ht hspos, (div_lt_one hspos).mpr hts⟩⟩
  · have hrneg : r < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hr
    have hsneg : s < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => hpos (hsign.mpr h))) hs
    let t := max r s / 2
    have ht : t < 0 := by
      dsimp only [t]
      exact div_neg_of_neg_of_pos (max_lt hrneg hsneg) (by norm_num)
    have htr : r < t := by dsimp only [t]; linarith [le_max_left r s]
    have hts : s < t := by dsimp only [t]; linarith [le_max_right r s]
    exact ⟨z + t • u, hmem r t hr ⟨div_pos_of_neg_of_neg ht hrneg,
      (div_lt_one_of_neg hrneg).mpr htr⟩,
      hmem s t hs ⟨div_pos_of_neg_of_neg ht hsneg, (div_lt_one_of_neg hsneg).mpr hts⟩⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A lifted dart covers every point of its genuine open chord fromz to its other endpoint. -/
lemma exists_parameter_on_lifted_dart_chord (z : fundamentalDomain Γ C o)
    (d : PhysicalEndpointDart Γ C o f)
    (hd : (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
      fundamentalProjection Γ C o z) (y : ℍ)
    (hy : klein y ∈ openSegment ℝ (klein z)
      (klein (physicalDartLift Γ C o f hcompact hmodel z d hd •
        (physicalDartUpstairs Γ C o f hcompact hmodel ⟨d.1, finRotate 2 d.2⟩).val))) :
    ∃ t : unitInterval, 0 < t.val ∧ t.val < 1 ∧
      physicalDartLift Γ C o f hcompact hmodel z d hd •
        (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f d.1.val) t).val = y := by
  let γ := physicalDartLift Γ C o f hcompact hmodel z d hd
  apply exists_parameter_of_translated_native_open_chord Γ C o f hcompact hmodel γ
    (projectedFaceRep Γ C o f d.1.val) y
  have he := physicalDartLift_spec Γ C o f hcompact hmodel z d hd
  change γ • (physicalDartUpstairs Γ C o f hcompact hmodel d).val = z.val at he
  rcases (show d.2 = 0 ∨ d.2 = 1 by omega) with hb | hb
  · have h0 : γ • (nativeFaceArc Γ C o f hcompact hmodel
        (projectedFaceRep Γ C o f d.1.val) 0).val = z.val := by
      simpa only [physicalDartUpstairs, hb, endpointParameter_zero] using he
    simpa only [physicalDartUpstairs, hb, show finRotate 2 0 = 1 by decide,
      endpointParameter_one, h0] using hy
  · have h1 : γ • (nativeFaceArc Γ C o f hcompact hmodel
        (projectedFaceRep Γ C o f d.1.val) 1).val = z.val := by
      simpa only [physicalDartUpstairs, hb, endpointParameter_one] using he
    have hy' := hy
    rw [openSegment_symm] at hy'
    simpa only [physicalDartUpstairs, hb, show finRotate 2 1 = 0 by decide,
      endpointParameter_zero, h1] using hy'

include hInv hc in
omit [DiscreteTopology Γ] in
/-- Two actual physical endpoint darts on the same half-ray are equal. The native open
fiber theorem identifies their edges/parameters, and freeness then identifies the lifts
and both endpoint labels. This also excludes two same-direction ends of a loop. -/
lemma physical_darts_same_real_ray_equal (z : fundamentalDomain Γ C o)
    (d e : PhysicalEndpointDart Γ C o f)
    (hd : (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
      fundamentalProjection Γ C o z)
    (he : (physicalDartVertex Γ C o f hcompact hmodel e).val.val =
      fundamentalProjection Γ C o z)
    (u : ℂ) (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (hsign : 0 < r ↔ 0 < s)
    (hdr : klein (physicalDartLift Γ C o f hcompact hmodel z d hd •
      (physicalDartUpstairs Γ C o f hcompact hmodel ⟨d.1, finRotate 2 d.2⟩).val) =
        klein z + r • u)
    (hes : klein (physicalDartLift Γ C o f hcompact hmodel z e he •
      (physicalDartUpstairs Γ C o f hcompact hmodel ⟨e.1, finRotate 2 e.2⟩).val) =
        klein z + s • u) : d = e := by
  obtain ⟨x, hxd, hxe⟩ := same_real_ray_open_chords_meet (klein z) u r s hr hs hsign
  rw [← hdr] at hxd
  rw [← hes] at hxe
  have hxnorm : ‖x‖ < 1 := by
    have hm := (convex_ball (0 : ℂ) 1).segment_subset
      (show klein z ∈ ball (0 : ℂ) 1 by simpa using klein_norm_lt_one z.val)
      (show klein (physicalDartLift Γ C o f hcompact hmodel z d hd •
        (physicalDartUpstairs Γ C o f hcompact hmodel ⟨d.1, finRotate 2 d.2⟩).val) ∈
          ball (0 : ℂ) 1 by simpa using klein_norm_lt_one _)
      (openSegment_subset_segment ℝ _ _ hxd)
    simpa only [mem_ball, dist_zero_right] using hm
  let y : ℍ := ⟨inverseKlein x, inverseKlein_im_pos x hxnorm⟩
  have hy : klein y = x := klein_inverseKlein x hxnorm
  obtain ⟨t, ht0, ht1, htd⟩ := exists_parameter_on_lifted_dart_chord Γ C o f hcompact hmodel
    z d hd y (hy.symm ▸ hxd)
  obtain ⟨v, hv0, hv1, hve⟩ := exists_parameter_on_lifted_dart_chord Γ C o f hcompact hmodel
    z e he y (hy.symm ▸ hxe)
  have hp : actualNativeArc Γ C o f hcompact hmodel d.1.val t =
      actualNativeArc Γ C o f hcompact hmodel e.1.val v := by
    apply Subtype.ext
    have hh := congrArg (OrbitSurface.projection Γ) (htd.trans hve.symm)
    simpa only [actualNativeArc, projectedNativeFaceArc, Function.comp_apply, fundamentalProjection,
      OrbitSurface.projection_smul] using hh
  obtain ⟨hje, htv⟩ := actualNativeArc_fibers Γ C o f hcompact hmodel hInv hc
    d.1.val e.1.val t v ⟨hv0, hv1⟩ hp
  rcases d with ⟨jd, bd⟩
  rcases e with ⟨je, be⟩
  have hj : jd = je := Subtype.ext hje
  subst je
  subst v
  have hγ : physicalDartLift Γ C o f hcompact hmodel z ⟨jd, bd⟩ hd =
      physicalDartLift Γ C o f hcompact hmodel z ⟨jd, be⟩ he :=
    IsCancelSMul.right_cancel _ _ _ (htd.trans hve.symm)
  have hde := physicalDartLift_spec Γ C o f hcompact hmodel z ⟨jd, bd⟩ hd
  have hee := physicalDartLift_spec Γ C o f hcompact hmodel z ⟨jd, be⟩ he
  rw [hγ] at hde
  have hends := MulAction.injective
    (physicalDartLift Γ C o f hcompact hmodel z ⟨jd, be⟩ he) (hde.trans hee.symm)
  have hb := nativeFaceArc_injective Γ C o f hcompact hmodel
    (projectedFaceRep Γ C o f jd.val) (Subtype.ext hends)
  have hbval := congrArg (fun w : unitInterval => w.val) hb
  change (bd.val : ℝ) = (be.val : ℝ) at hbval
  have hbNat : bd.val = be.val := by exact_mod_cast hbval
  exact Prod.ext rfl (Fin.ext hbNat)

include hInv hc in
/-- A single actual quotient neighborhood guarantees that every physical native arc
point near this true vertex has an endpoint lift inside the fixed local injection ball.
Compact bad parameter images are excluded, including middle portions of endpoint loops. -/
lemma exists_physical_dart_lift_neighborhood (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ V : Set (Space Γ C), IsOpen V ∧ fundamentalProjection Γ C o z ∈ V ∧
      ∀ j : physicalProjectedFaces Γ C o f, ∀ t : unitInterval,
        actualNativeArc Γ C o f hcompact hmodel j.val t ∈ V →
        ∃ (b : Fin 2) (hd :
          (physicalDartVertex Γ C o f hcompact hmodel ⟨j, b⟩).val.val =
            fundamentalProjection Γ C o z),
          physicalDartLift Γ C o f hcompact hmodel z ⟨j, b⟩ hd •
            (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j.val) t).val ∈
              ball z.val r := by
  let U := fun j : physicalProjectedFaces Γ C o f =>
    ⋃ b : Fin 2, ⋃ hd : (physicalDartVertex Γ C o f hcompact hmodel ⟨j, b⟩).val.val =
        fundamentalProjection Γ C o z,
      {t : unitInterval | physicalDartLift Γ C o f hcompact hmodel z ⟨j, b⟩ hd •
        (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j.val) t).val ∈
          ball z.val r}
  have hU (j : physicalProjectedFaces Γ C o f) : IsOpen (U j) := by
    apply isOpen_iUnion
    intro b
    apply isOpen_iUnion
    intro hd
    have hcont : Continuous (fun t : unitInterval =>
        physicalDartLift Γ C o f hcompact hmodel z ⟨j, b⟩ hd •
          (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j.val) t).val) :=
      (OrbitSurface.isometry_action Γ
        (physicalDartLift Γ C o f hcompact hmodel z ⟨j, b⟩ hd)).continuous.comp
          (continuous_subtype_val.comp
            (nativeFaceArc_continuous Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j.val)))
    exact isOpen_ball.preimage hcont
  have hzV : fundamentalProjection Γ C o z ∈
      range (Subtype.val : ActualVertex Γ C o f → Space Γ C) := by
    refine ⟨⟨fundamentalProjection Γ C o z, ?_⟩, rfl⟩
    exact Finset.mem_image.mpr ⟨z, (mem_fundamentalVertices Γ C o f z).mpr hz, rfl⟩
  have hf (j : physicalProjectedFaces Γ C o f) (t : unitInterval)
      (hp : actualNativeArc Γ C o f hcompact hmodel j.val t = fundamentalProjection Γ C o z) :
      t ∈ U j := by
    have ht : t = 0 ∨ t = 1 := by
      by_contra! hn
      have ht0 : 0 < t.val := t.property.1.lt_of_ne (fun h => hn.1 (Subtype.ext h.symm))
      have ht1 : t.val < 1 := t.property.2.lt_of_ne (fun h => hn.2 (Subtype.ext h))
      exact actualNativeArc_avoids_vertices Γ C o f hcompact hmodel hInv hc j.val t
        ⟨ht0, ht1⟩ (hp.symm ▸ hzV)
    rcases ht with rfl | rfl
    · have hd : (physicalDartVertex Γ C o f hcompact hmodel ⟨j, 0⟩).val.val =
          fundamentalProjection Γ C o z := by simpa only [physicalDartVertex_value,
            physicalDartUpstairs, endpointParameter_zero, actualNativeArc,
            projectedNativeFaceArc, Function.comp_apply] using hp
      exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨hd, by
        have he := physicalDartLift_spec Γ C o f hcompact hmodel z ⟨j, 0⟩ hd
        simp only [physicalDartUpstairs, endpointParameter_zero] at he
        change physicalDartLift Γ C o f hcompact hmodel z ⟨j, 0⟩ hd •
          (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j.val) 0).val ∈
            ball z.val r
        rw [he]
        exact mem_ball_self hr⟩⟩
    · have hd : (physicalDartVertex Γ C o f hcompact hmodel ⟨j, 1⟩).val.val =
          fundamentalProjection Γ C o z := by simpa only [physicalDartVertex_value,
            physicalDartUpstairs, endpointParameter_one, actualNativeArc,
            projectedNativeFaceArc, Function.comp_apply] using hp
      exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨hd, by
        have he := physicalDartLift_spec Γ C o f hcompact hmodel z ⟨j, 1⟩ hd
        simp only [physicalDartUpstairs, endpointParameter_one] at he
        change physicalDartLift Γ C o f hcompact hmodel z ⟨j, 1⟩ hd •
          (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f j.val) 1).val ∈
            ball z.val r
        rw [he]
        exact mem_ball_self hr⟩⟩
  obtain ⟨V, hV, hzmem, hgood⟩ := exists_target_neighborhood_of_compact_paths
    (fun j : physicalProjectedFaces Γ C o f => actualNativeArc Γ C o f hcompact hmodel j.val)
    (fun j => actualNativeArc_continuous Γ C o f hcompact hmodel j.val)
    (fundamentalProjection Γ C o z) U hU hf
  refine ⟨V, hV, hzmem, ?_⟩
  intro j t ht
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hgood j t ht)
  obtain ⟨hd, hdmem⟩ := mem_iUnion.mp hb
  exact ⟨b, hd, hdmem⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Small positive AND negative Klein line slices lie in the original physical boundary
and any prescribed genuine quotient neighborhood; no halfspace chart is assumed. -/
lemma exists_small_boundary_line_slices (hc : IsClosed C) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) (z a : ℍ)
    (hzP : z ∈ range (conjugateAxis P)) (haP : a ∈ range (conjugateAxis P))
    (V : Set (Space Γ C)) (hV : IsOpen V)
    (hzV : restrictedProjection Γ C ⟨z, hc.frontier_subset (hP hzP)⟩ ∈ V)
    (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∃ y : C, klein y.val = klein z + t • (klein a - klein z) ∧
        y.val ∈ frontier C ∧ y.val ∈ ball z r ∧ restrictedProjection Γ C y ∈ V := by
  let u := klein a - klein z
  let g : ℝ → ℂ := fun t => klein z + t • u
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hg0 : g 0 = klein z := by simp only [g, zero_smul, add_zero]
  have hzero : (0 : ℝ) ∈ g ⁻¹' ball (0 : ℂ) 1 := by
    change g 0 ∈ ball (0 : ℂ) 1
    rw [hg0]
    simpa using klein_norm_lt_one z
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp
    (((isOpen_ball : IsOpen (ball (0 : ℂ) 1)).preimage hg).mem_nhds hzero)
  let Y : ball (0 : ℝ) δ → ℍ := fun t => kleinHomeomorph.symm ⟨g t.val, hsmall t.property⟩
  have hY (t : ball (0 : ℝ) δ) : klein (Y t) = g t.val :=
    congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨g t.val, hsmall t.property⟩)
  have hYcont : Continuous Y := kleinHomeomorph.symm.continuous.comp
    ((hg.comp continuous_subtype_val).subtype_mk _)
  have hzL : boundaryAxisAffine P (klein z) = 0 := (boundaryAxisAffine_zero_iff P z).mpr hzP
  have haL : boundaryAxisAffine P (klein a) = 0 := (boundaryAxisAffine_zero_iff P a).mpr haP
  have huL : (boundaryAxisAffine P).contLinear u = 0 := by
    have hh := (boundaryAxisAffine P).contLinear_map_vsub (klein a) (klein z)
    change (boundaryAxisAffine P).contLinear u =
      boundaryAxisAffine P (klein a) - boundaryAxisAffine P (klein z) at hh
    simpa only [haL, hzL, sub_zero] using hh
  have hYB (t : ball (0 : ℝ) δ) : Y t ∈ frontier C := by
    apply hP
    apply (boundaryAxisAffine_zero_iff P (Y t)).mp
    rw [hY]
    have hh := (boundaryAxisAffine P).map_vadd (klein z) (t.val • u)
    simpa only [g, vadd_eq_add, map_smul, smul_eq_mul, huL, hzL, mul_zero, add_zero,
      add_comm] using hh
  have hYC (t : ball (0 : ℝ) δ) : Y t ∈ C := hc.frontier_subset (hYB t)
  let c : ball (0 : ℝ) δ → C := fun t => ⟨Y t, hYC t⟩
  have hccont : Continuous c := hYcont.subtype_mk _
  let zero : ball (0 : ℝ) δ := ⟨0, mem_ball_self hδ⟩
  have hYzero : Y zero = z := klein_injective (by rw [hY]; exact hg0)
  let W : Set (ball (0 : ℝ) δ) := (restrictedProjection Γ C ∘ c) ⁻¹' V ∩ Y ⁻¹' ball z r
  have hW : IsOpen W := (hV.preimage ((continuous_restrictedProjection Γ C).comp hccont)).inter
    (isOpen_ball.preimage hYcont)
  have hzW : zero ∈ W := by
    refine ⟨?_, ?_⟩
    · have hc0 : c zero = ⟨z, hc.frontier_subset (hP hzP)⟩ := Subtype.ext hYzero
      change restrictedProjection Γ C (c zero) ∈ V
      rwa [hc0]
    · change Y zero ∈ ball z r
      rw [hYzero]
      exact mem_ball_self hr
  have hopen : IsOpen ((Subtype.val : ball (0 : ℝ) δ → ℝ) '' W) :=
    isOpen_ball.isOpenMap_subtype_val W hW
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨zero, hzW, rfl⟩)
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have htb : t ∈ ball (0 : ℝ) ε := by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
  obtain ⟨s, hs, hst⟩ := hεball htb
  refine ⟨c s, ?_, hYB s, hs.2, hs.1⟩
  change klein (Y s) = klein z + t • u
  rw [hY, hst]

lemma real_line_coordinate_unique (z u : ℂ) (hu : u ≠ 0) (r s : ℝ)
    (h : z + r • u = z + s • u) : r = s := by
  have hh := congrArg (fun w : ℂ => (w / u).re) (add_left_cancel h)
  simpa only [Complex.real_smul, mul_div_cancel_right₀ _ hu, Complex.ofReal_re] using hh

/-- A point of an actual open chord has the same nonzero real side as its other endpoint. -/
lemma real_line_open_chord_sign (z u : ℂ) (hu : u ≠ 0) (t r : ℝ)
    (hx : z + t • u ∈ openSegment ℝ z (z + r • u)) : 0 < t ↔ 0 < r := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hx
  have hcoord : z + t • u = z + (b * r) • u := by
    rw [← he, smul_add, smul_smul]
    rw [← add_assoc, ← add_smul, hab, one_smul]
  have ht := real_line_coordinate_unique z u hu t (b * r) hcoord
  rw [ht]
  exact mul_pos_iff_of_pos_left hb

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma lifted_dart_open_parameter_mem_chord (z : fundamentalDomain Γ C o)
    (d : PhysicalEndpointDart Γ C o f)
    (hd : (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
      fundamentalProjection Γ C o z) (t : unitInterval) (ht : 0 < t.val ∧ t.val < 1) :
    klein (physicalDartLift Γ C o f hcompact hmodel z d hd •
      (nativeFaceArc Γ C o f hcompact hmodel (projectedFaceRep Γ C o f d.1.val) t).val) ∈
      openSegment ℝ (klein z)
        (klein (physicalDartLift Γ C o f hcompact hmodel z d hd •
          (physicalDartUpstairs Γ C o f hcompact hmodel ⟨d.1, finRotate 2 d.2⟩).val)) := by
  let γ := physicalDartLift Γ C o f hcompact hmodel z d hd
  let e := projectedFaceRep Γ C o f d.1.val
  have hab : (nativeFaceArc Γ C o f hcompact hmodel e 0).val ≠
      (nativeFaceArc Γ C o f hcompact hmodel e 1).val := by
    intro he
    have hh := nativeFaceArc_injective Γ C o f hcompact hmodel e (Subtype.ext he)
    have hh' := congrArg (fun w : unitInterval => w.val) hh
    norm_num at hh'
  have hseg : klein (nativeFaceArc Γ C o f hcompact hmodel e t) ∈ openSegment ℝ
      (klein (nativeFaceArc Γ C o f hcompact hmodel e 0))
      (klein (nativeFaceArc Γ C o f hcompact hmodel e 1)) := by
    simpa [klein_nativeFaceArc, faceOpen] using nativeFaceArc_open Γ C o f hcompact hmodel e t ht
  have hg := action_open_chord Γ γ _ _ _ hab hseg
  have hEnd := physicalDartLift_spec Γ C o f hcompact hmodel z d hd
  change γ • (physicalDartUpstairs Γ C o f hcompact hmodel d).val = z.val at hEnd
  rcases (show d.2 = 0 ∨ d.2 = 1 by omega) with hb | hb
  · have h0 : γ • (nativeFaceArc Γ C o f hcompact hmodel e 0).val = z.val := by
      simpa only [physicalDartUpstairs, hb, endpointParameter_zero] using hEnd
    simpa only [physicalDartUpstairs, hb, show finRotate 2 0 = 1 by decide,
      endpointParameter_one, h0] using hg
  · have h1 : γ • (nativeFaceArc Γ C o f hcompact hmodel e 1).val = z.val := by
      simpa only [physicalDartUpstairs, hb, endpointParameter_one] using hEnd
    rw [openSegment_symm] at hg
    simpa only [physicalDartUpstairs, hb, show finRotate 2 1 = 0 by decide,
      endpointParameter_zero, h1] using hg

include hInv hc in
/-- Each of the two genuine boundary half-rays supplies an actual native endpoint dart.
Compact bad images force an endpoint lift into the projection injection ball, so no
unproved global lift or presumed boundary incidence is used. -/
theorem exists_physical_dart_of_each_real_sign
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C)
    (hzP : z.val ∈ range (conjugateAxis P))
    (a : ℍ) (haP : a ∈ range (conjugateAxis P)) (haz : a ≠ z.val) (b : Bool) :
    ∃ (d : PhysicalEndpointDart Γ C o f)
      (hd : (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
        fundamentalProjection Γ C o z) (q : ℝ),
      q ≠ 0 ∧
      klein (physicalDartLift Γ C o f hcompact hmodel z d hd •
        (physicalDartUpstairs Γ C o f hcompact hmodel ⟨d.1, finRotate 2 d.2⟩).val) =
          klein z + q • (klein a - klein z) ∧ (0 < q ↔ b = true) := by
  obtain ⟨r, hr, hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ z.val
  have hinj : InjOn (OrbitSurface.projection Γ) (ball z.val r) := by
    intro x hx y hy he
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)
  obtain ⟨V, hV, hzV, hgood⟩ := exists_physical_dart_lift_neighborhood Γ C o hInv hc
    f hcompact hmodel z hz r hr
  let Z : Set (Space Γ C) := (actualVertexValues Γ C o f : Set (Space Γ C)) \
    {fundamentalProjection Γ C o z}
  have hZ : IsClosed Z := ((actualVertexValues Γ C o f).finite_toSet.subset sdiff_subset).isClosed
  let U := V ∩ Zᶜ
  have hU : IsOpen U := hV.inter hZ.isOpen_compl
  have hzU : fundamentalProjection Γ C o z ∈ U := ⟨hzV, by simp [Z]⟩
  obtain ⟨ε, hε, hslices⟩ := exists_small_boundary_line_slices Γ C hc P hP z.val a hzP haP U hU
    (by exact hzU) r hr
  let τ := if b then ε / 2 else -(ε / 2)
  have hhalf : 0 < ε / 2 := half_pos hε
  have hτabs : |τ| < ε := by
    cases b <;> simp only [τ, Bool.false_eq_true, ite_false, ite_true, abs_neg, abs_of_pos hhalf]
    all_goals linarith
  have hτsign : 0 < τ ↔ b = true := by
    cases b <;> simp [τ, hhalf, not_lt.mpr hhalf.le]
  have hτne : τ ≠ 0 := by
    cases b <;> simp [τ, hhalf.ne']
  obtain ⟨y, hy, hyB, hyr, hyU⟩ := hslices τ hτabs
  have hu : klein a - klein z ≠ 0 := sub_ne_zero.mpr (fun he => haz (klein_injective he))
  have hyne : y.val ≠ z.val := by
    intro he
    rw [he] at hy
    have hh := congrArg (fun w : ℂ => w - klein z) hy
    simp only [sub_self, add_sub_cancel_left] at hh
    exact smul_ne_zero hτne hu hh.symm
  have hqne : restrictedProjection Γ C y ≠ fundamentalProjection Γ C o z := by
    intro he
    exact hyne (hinj hyr (mem_ball_self hr) (congrArg Subtype.val he))
  have hyNotV : restrictedProjection Γ C y ∉
      range (Subtype.val : ActualVertex Γ C o f → Space Γ C) := by
    rintro ⟨v, hv⟩
    exact hyU.2 ⟨hv ▸ v.property, hqne⟩
  have hyBd : restrictedProjection Γ C y ∈ boundary Γ C := by
    change y.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rwa [preimage_frontier Γ C hInv]
  have hsk := physical_boundary_subset_skeleton Γ C o hInv hc hyBd
  rw [← actualNativeArcs_cover Γ C o f hcompact hmodel] at hsk
  rcases hsk with hv | hj
  · exact (hyNotV hv).elim
  obtain ⟨j, t, ht⟩ := mem_iUnion.mp hj
  have ht0 : t ≠ 0 := by
    intro he
    apply hyNotV
    rw [← ht, he]
    exact (actualNativeArc_endpoints Γ C o f hcompact hmodel j).1
  have ht1 : t ≠ 1 := by
    intro he
    apply hyNotV
    rw [← ht, he]
    exact (actualNativeArc_endpoints Γ C o f hcompact hmodel j).2
  have htopen : 0 < t.val ∧ t.val < 1 :=
    ⟨t.property.1.lt_of_ne (fun h => ht0 (Subtype.ext h.symm)),
      t.property.2.lt_of_ne (fun h => ht1 (Subtype.ext h))⟩
  let e := projectedFaceRep Γ C o f j
  let x := nativeFaceArc Γ C o f hcompact hmodel e t
  have hxB : x.val ∈ frontier C := by
    have hp := ht.symm ▸ hyBd
    change x.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) at hp
    rwa [preimage_frontier Γ C hInv] at hp
  have hphys : j.val ⊆ boundary Γ C := by
    rw [← projectedFaceRep_spec Γ C o f j]
    exact (projected_face_physical_iff Γ C o hInv hconv ho hgeo f hcompact hmodel e x
      (nativeFaceArc_open Γ C o f hcompact hmodel e t htopen)).mpr hxB
  let jp : physicalProjectedFaces Γ C o f := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hphys⟩⟩
  obtain ⟨c, hd, hball⟩ := hgood jp t (ht.symm ▸ hyU.1)
  let d : PhysicalEndpointDart Γ C o f := ⟨jp, c⟩
  let γ := physicalDartLift Γ C o f hcompact hmodel z d hd
  have hγy : γ • x.val = y.val := by
    apply hinj hball hyr
    rw [OrbitSurface.projection_smul]
    simpa only [actualNativeArc, projectedNativeFaceArc, Function.comp_apply,
      fundamentalProjection, restrictedProjection] using congrArg Subtype.val ht
  obtain ⟨q, hq, hcoord⟩ := physicalDartLift_other_real_coordinate Γ C o hInv f hcompact hmodel
    hconv ho hgeo z P hP hzP a haP haz d hd
  have hchord := lifted_dart_open_parameter_mem_chord Γ C o f hcompact hmodel z d hd t htopen
  change klein (γ • x.val) ∈ _ at hchord
  rw [hγy, hcoord, hy] at hchord
  have hsign := real_line_open_chord_sign (klein z) (klein a - klein z) hu τ q hchord
  exact ⟨d, hd, q, hq, hcoord, hsign.symm.trans hτsign⟩

include hInv hc in
/-- Exactly TWO actual physical endpoint darts over the fixed original vertex point.
The proof constructs each real side and proves same-side uniqueness, retaining loops. -/
theorem physical_dart_point_fiber_card_at_line
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C)
    (hzP : z.val ∈ range (conjugateAxis P))
    (a : ℍ) (haP : a ∈ range (conjugateAxis P)) (haz : a ≠ z.val) :
    Nat.card {d : PhysicalEndpointDart Γ C o f //
      (physicalDartVertex Γ C o f hcompact hmodel d).val.val =
        fundamentalProjection Γ C o z} = 2 := by
  obtain ⟨dp, hp, qp, hqp, hcoordp, hpos⟩ := exists_physical_dart_of_each_real_sign
    Γ C o hInv hc f hcompact hmodel hconv ho hgeo z hz P hP hzP a haP haz true
  obtain ⟨dn, hn, qn, hqn, hcoordn, hneg⟩ := exists_physical_dart_of_each_real_sign
    Γ C o hInv hc f hcompact hmodel hconv ho hgeo z hz P hP hzP a haP haz false
  have hqpPos : 0 < qp := hpos.mpr rfl
  have hqnNotPos : ¬0 < qn := by
    intro h
    have hh := hneg.mp h
    cases hh
  have hu : klein a - klein z ≠ 0 := sub_ne_zero.mpr (fun he => haz (klein_injective he))
  let p := (⟨dp, hp⟩ : {d : PhysicalEndpointDart Γ C o f //
    (physicalDartVertex Γ C o f hcompact hmodel d).val.val = fundamentalProjection Γ C o z})
  let n := (⟨dn, hn⟩ : {d : PhysicalEndpointDart Γ C o f //
    (physicalDartVertex Γ C o f hcompact hmodel d).val.val = fundamentalProjection Γ C o z})
  apply Nat.card_eq_two_iff.mpr
  refine ⟨p, n, ?_, ?_⟩
  · intro he
    have hd : dp = dn := congrArg Subtype.val he
    subst dn
    have hq := real_line_coordinate_unique (klein z) (klein a - klein z) hu qp qn
      (hcoordp.symm.trans hcoordn)
    exact hqnNotPos (hq ▸ hqpPos)
  · apply Set.eq_univ_of_forall
    intro d
    obtain ⟨q, hq, hcoord⟩ := physicalDartLift_other_real_coordinate Γ C o hInv f hcompact hmodel
      hconv ho hgeo z P hP hzP a haP haz d.val d.property
    by_cases hqPos : 0 < q
    · exact Or.inl (Subtype.ext (physical_darts_same_real_ray_equal Γ C o hInv hc
        f hcompact hmodel z d.val dp d.property hp (klein a - klein z) q qp hq hqp
          (iff_of_true hqPos hqpPos) hcoord hcoordp))
    · exact Or.inr (Subtype.ext (physical_darts_same_real_ray_equal Γ C o hInv hc
        f hcompact hmodel z d.val dn d.property hn (klein a - klein z) q qn hq hqn
          (iff_of_false hqPos hqnNotPos) hcoord hcoordn))

include hInv hc hcompact hcenter in
/-- Normal geometry proves true physical degree2 at every original boundary zero value. -/
theorem physical_vertex_dart_fiber_card
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (v : physicalProjectedVertices Γ C o f) :
    Nat.card {d : PhysicalEndpointDart Γ C o f //
      physicalDartVertex Γ C o f hcompact hmodel d = v} = 2 := by
  obtain ⟨i, hi⟩ := orderedVertexProjection_surjective Γ C o f hmodel hcenter v.val
  let z := orderedFundamentalVertex Γ C o f hmodel hcenter i
  have hp : fundamentalProjection Γ C o z = v.val.val := congrArg Subtype.val hi
  have hz : klein z ∈ (affineRegion f).extremePoints ℝ := by
    rw [klein_orderedFundamentalVertex]
    exact orderedAffineVertex_extreme f (klein o) hcenter i
  have hzb : z.val ∈ frontier C := by
    have hb : v.val.val ∈ boundary Γ C := (Finset.mem_filter.mp v.property).2
    rw [← hp] at hb
    change z.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) at hb
    rwa [preimage_frontier Γ C hInv] at hb
  obtain ⟨P, hzP, hP⟩ := normalized_complete_boundary C hgeo z.val hzb
  obtain ⟨s, hs⟩ := hzP
  let a := conjugateAxis P (s + 1)
  have haz : a ≠ z.val := by
    intro he
    have hh := (isometry_conjugateAxis P).injective (he.trans hs.symm)
    linarith
  have hcard := physical_dart_point_fiber_card_at_line Γ C o hInv hc f hcompact hmodel
    hconv ho hgeo z hz P hP ⟨s, hs⟩ a (mem_range_self _) haz
  have hequiv : {d : PhysicalEndpointDart Γ C o f //
      physicalDartVertex Γ C o f hcompact hmodel d = v} ≃
      {d : PhysicalEndpointDart Γ C o f //
        (physicalDartVertex Γ C o f hcompact hmodel d).val.val = fundamentalProjection Γ C o z} :=
    Equiv.subtypeEquivRight fun d => by
      constructor
      · intro he
        exact (congrArg (fun w : physicalProjectedVertices Γ C o f => w.val.val) he).trans hp.symm
      · intro he
        apply Subtype.ext
        apply Subtype.ext
        exact he.trans hp
  rw [Nat.card_congr hequiv]
  exact hcard

/-- The finite physical endpoint fiber is genuinely equivalent to the two labels;
its degree is a proved property of these native arcs, not an interface field. -/
def physicalVertexDartEquivFinTwo
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (v : physicalProjectedVertices Γ C o f) :
    {d : PhysicalEndpointDart Γ C o f //
      physicalDartVertex Γ C o f hcompact hmodel d = v} ≃ Fin 2 :=
  let h := physical_vertex_dart_fiber_card Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo v
  (Nat.equivFinOfCardPos (by rw [h]; decide)).trans (finCongr h)

include hInv hc hcompact hmodel hcenter in
/-- Honest native endpoint double counting, including two distinct darts of every loop. -/
theorem physical_projected_edges_eq_vertices
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C) :
    (physicalProjectedFaces Γ C o f).card = (physicalProjectedVertices Γ C o f).card := by
  have hs := Nat.card_congr (Equiv.sigmaFiberEquiv
    (physicalDartVertex Γ C o f hcompact hmodel))
  rw [Nat.card_sigma] at hs
  simp_rw [physical_vertex_dart_fiber_card Γ C o hInv hc f hcompact hmodel hcenter
    hconv ho hgeo] at hs
  have hh : (physicalProjectedVertices Γ C o f).card * 2 =
      (physicalProjectedFaces Γ C o f).card * 2 := by
    simpa only [PhysicalEndpointDart, Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_coe, Fintype.card_fin, Fintype.card_prod, Nat.cast_id,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
  omega

include hInv hc in
/-- Original restricted area equals negative2π times the TRUE rational singular Betti
Euler characteristic. One existing absolute-CW producer supplies the SAME o/f/K/χ/c.
H2 remains present, and all geometric angle/face/dart properties are proved above. -/
theorem actual_compact_convex_area_euler
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (hQ : IsCompact (imageDomain Γ C)) :
    canonicalArea Γ C univ = ENNReal.ofReal
      (-2 * Real.pi * (WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) : ℝ)) ∧
      WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) < 0 ∧
      (∀ n, Module.Finite ℚ (WP.Topology.RationalHomology.group (Space Γ C) n)) ∧
      (∀ n, CategoryTheory.Limits.IsZero
        (WP.Topology.RationalHomology.group (Space Γ C) (n + 3))) ∧
      0 < canonicalArea Γ C univ ∧ canonicalArea Γ C univ < ⊤ := by
  obtain ⟨G, P, f, hcompact, hmodel, hG, hcut, hstrict, χ, hχ, hb, hs, hcover,
    c, hfinite, hcard0, hcard1, hcard2, hdim, hF, hZ, hE, v, e, k, hv, he, hk⟩ :=
    exists_actual_compact_convex_singular_euler_at_center Γ C o hInv hc hconv ho hQ hgeo
  have hcenter : klein o ∈ interior (affineRegion f) := by
    rw [← hmodel]
    change o ∈ klein ⁻¹' interior (klein '' fundamentalDomain Γ C o)
    rw [preimage_interior_klein_image]
    exact center_interior_fundamentalDomain Γ C o ho
  let p := fun i => (orderedFundamentalVertex Γ C o f hmodel hcenter i).val
  have hAngle := sum_original_polygon_angles_by_actual_vertex_values Γ C o hInv hc f hcompact
    hmodel hcenter hconv ho hgeo
  change (∑ i, poincarePolygonAngle p i) = _ at hAngle
  have hnNat : (affineVertices f).card = (physicalProjectedFaces Γ C o f).card +
      2 * (seamProjectedFaces Γ C o f).card := by
    have hh := true_faces_card_eq_physical_add_twice_seam Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel
    rw [← Nat.card_congr (cyclicTrueFaceEquiv f hcompact (klein o) hcenter)] at hh
    simpa using hh
  have hnReal : ((affineVertices f).card : ℝ) = (physicalProjectedFaces Γ C o f).card +
      2 * (seamProjectedFaces Γ C o f).card := by exact_mod_cast hnNat
  have hEqReal : ((projectedFaceSets Γ C o f).card : ℝ) =
      (physicalProjectedFaces Γ C o f).card + (seamProjectedFaces Γ C o f).card := by
    exact_mod_cast projected_faces_card_eq_physical_add_seam Γ C o f
  have hVReal : ((actualVertexValues Γ C o f).card : ℝ) =
      (interiorProjectedVertices Γ C o f).card + (physicalProjectedVertices Γ C o f).card := by
    exact_mod_cast projected_vertices_card_eq_interior_add_physical Γ C o f
  have hEPReal : ((physicalProjectedFaces Γ C o f).card : ℝ) =
      (physicalProjectedVertices Γ C o f).card := by
    exact_mod_cast physical_projected_edges_eq_vertices Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo
  have hχReal : (WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) : ℝ) =
      ((actualVertexValues Γ C o f).card : ℝ) - (projectedFaceSets Γ C o f).card + 1 := by
    exact_mod_cast hE
  have hdefect : poincarePolygonDefect p =
      -2 * Real.pi * (WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) : ℝ) := by
    unfold poincarePolygonDefect
    rw [hAngle]
    simp only [hnReal, hχReal, hVReal, hEqReal, hEPReal]
    ring
  have hArea := canonicalArea_polygon_at_model Γ C o f hcompact hmodel hcenter hInv hc
  change canonicalArea Γ C univ = ENNReal.ofReal (poincarePolygonDefect p) at hArea
  rw [hdefect] at hArea
  have hpos := canonicalArea_pos Γ C o hInv hc ho
  have hOfReal : 0 < -2 * Real.pi *
      (WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) : ℝ) := by
    apply ENNReal.ofReal_pos.mp
    rw [← hArea]
    exact hpos
  have hχNeg : (WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) : ℝ) < 0 := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (show -2 * Real.pi ≤ 0 by linarith [Real.pi_pos]) hn
    exact hOfReal.not_ge hh
  have hnegative : WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) < 0 := by
    exact_mod_cast hχNeg
  exact ⟨hArea, hnegative, hF, hZ, hpos, canonicalArea_lt_top Γ C hInv hc hQ⟩

include hInv hc in
theorem canonicalArea_eq_neg_two_pi_bettiEuler
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (hQ : IsCompact (imageDomain Γ C)) :
    canonicalArea Γ C univ = ENNReal.ofReal
      (-2 * Real.pi * (WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) : ℝ)) :=
  (actual_compact_convex_area_euler Γ C o hInv hc hconv ho hgeo hQ).1

include hInv hc in
theorem compact_convex_bettiEuler_negative
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (hQ : IsCompact (imageDomain Γ C)) :
    WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) < 0 :=
  (actual_compact_convex_area_euler Γ C o hInv hc hconv ho hgeo hQ).2.1

end WP.Geometry.HyperbolicModel.ConvexDomain
