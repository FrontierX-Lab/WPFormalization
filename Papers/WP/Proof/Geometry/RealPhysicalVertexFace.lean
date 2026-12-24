import Papers.WP.Proof.Geometry.ActualFiniteCutSideGluingHomeomorph

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CyclicBoundary
open Axial

/-- A genuine nonzero planar supporting functional has a nonzero tangent direction. -/
lemma exists_nonzero_complex_linear_kernel (L : ℂ →L[ℝ] ℝ) (w : ℂ) (hw : L w < 0) :
    ∃ v : ℂ, v ≠ 0 ∧ L v = 0 := by
  have decomp (z : ℂ) : L z = z.re * L 1 + z.im * L Complex.I := by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let v : ℂ := (-L Complex.I) • (1 : ℂ) + L 1 • Complex.I
  have hv : v ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    have hLI : L Complex.I = 0 := by simpa only [v, Complex.add_re, Complex.smul_re,
      Complex.one_re, smul_eq_mul, mul_one, Complex.I_re, mul_zero, add_zero, Complex.zero_re,
      neg_eq_zero] using hr
    have hL1 : L 1 = 0 := by
      simpa only [v, Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul,
        mul_zero, Complex.I_im, mul_one, zero_add, Complex.zero_im] using hi
    rw [decomp, hLI, hL1, mul_zero, mul_zero, add_zero] at hw
    exact (lt_irrefl 0) hw
  refine ⟨v, hv, ?_⟩
  dsimp only [v]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- A TRUE halfplane fan has an actual generator along its true boundary line. -/
lemma halfplane_fan_has_zero_generator {κ : Type*} (rays : κ → ℂ × ℂ)
    (hpos : ∀ i, 0 < cross (rays i).1 (rays i).2)
    (L : ℂ →L[ℝ] ℝ) (w : ℂ) (hw : L w < 0)
    (hcover : (⋃ i, positiveCone (rays i).1 (rays i).2) = {v | L v ≤ 0}) :
    ∃ (i : κ) (b : Bool), L (if b then (rays i).2 else (rays i).1) = 0 := by
  obtain ⟨v, hv, hLv⟩ := exists_nonzero_complex_linear_kernel L w hw
  have hmem : v ∈ ⋃ i, positiveCone (rays i).1 (rays i).2 := by
    rw [hcover]; exact hLv.le
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  have hLne : L ≠ 0 := by
    intro he
    simp only [he, zero_apply, lt_self_iff_false] at hw
  have hle (u : ℂ) (hu : u ∈ positiveCone (rays i).1 (rays i).2) : L u ≤ 0 := by
    have hh : u ∈ ⋃ j, positiveCone (rays j).1 (rays j).2 := mem_iUnion.mpr ⟨i, hu⟩
    rwa [hcover] at hh
  have hfront : v ∈ frontier (positiveCone (rays i).1 (rays i).2) :=
    supporting_zero_mem_frontier _ L.toContinuousAffineMap hLne hle hi hLv
  rcases cone_noninterior_eq_generator _ _ v (hpos i) hi hfront.2 hv with
    ⟨r, hr, he⟩ | ⟨r, hr, he⟩
  · refine ⟨i, false, ?_⟩
    have hh := congrArg L he
    rw [hLv, map_smul, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hr.ne'
  · refine ⟨i, true, ?_⟩
    have hh := congrArg L he
    rw [hLv, map_smul, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hr.ne'

/-- One actual physical OPEN chord point forces ALL REAL points of its entire chord
onto the same complete original boundary line. Ideal endpoints are not lifted. -/
lemma real_closed_chord_physical_of_open_point
    (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
    (a b : ℂ) (ha : a ∈ affineRegion f) (hb : b ∈ affineRegion f)
    (x : ℍ) (hx : klein x ∈ openSegment ℝ a b) (hxb : x ∈ frontier C) :
    ∀ y : ℍ, klein y ∈ segment ℝ a b → y ∈ frontier C := by
  obtain ⟨P, hxP, hP⟩ := normalized_complete_boundary C hgeo x hxb
  let A := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  have hs := boundaryAffine_domain_support C o hconv ho P hP
  have hle : ∀ z ∈ affineRegion f, A z ≤ 0 :=
    affine_nonpos_on_true_relative_closure Γ C o f hclosure A
      (fun y hy => hs.2 _ ⟨y, hy.2, rfl⟩)
  have hz : A (klein x) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff P x).mpr hxP)
  have he := affine_zero_endpoints_of_openSegment A a b (klein x) hx
    (hle a ha) (hle b hb) hz
  intro y hy
  have hy0 : A (klein y) = 0 := by
    obtain ⟨s, t, hs, ht, hst, hy⟩ := hy
    have hh := Convex.combo_affine_apply (f := A.toAffineMap) (x := a) (y := b) hst
    change A (s • a + t • b) = s * A a + t * A b at hh
    rw [hy, he.1, he.2, mul_zero, mul_zero, add_zero] at hh
    exact hh
  exact hP ((boundaryAxisAffine_zero_iff P y).mp ((centerOrientedAffine_zero _ _ _).mp hy0))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcenter : klein o ∈ interior (affineRegion f))
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hcompact : IsCompact (affineRegion f))
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)

include hc hclosure hpoint hsub hcompact hconv ho hgeo in
/-- Every ACTUAL physical vertex orbit meets a true physical cyclic side. A supporting
line touching only that vertex is not misdeclared to be a free edge. -/
theorem real_physical_vertex_incident_open_face (x : fundamentalDomain Γ C o)
    (hx : klein x ∈ (affineRegion f).extremePoints ℝ) (hxb : x.val ∈ frontier C) :
    ∃ (γ : incidentTiles Γ o x.val) (i : Fin (affineVertices f).card),
      (klein (realIncidentPoint Γ C o hInv x γ) = orderedAffineVertex f (klein o) hcenter i ∨
        klein (realIncidentPoint Γ C o hInv x γ) =
          orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
      ∃ w : ℍ, klein w ∈ openSegment ℝ (orderedAffineVertex f (klein o) hcenter i)
        (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
          w ∈ frontier C := by
  classical
  let _ := Fintype.ofFinite ι
  let rays := realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub x hx
  obtain ⟨L, hLstrict, hhalf⟩ := realIncidentCones_halfplane Γ C o hInv hc f hcenter
    hclosure hpoint hsub hcompact hconv ho hgeo x hx hxb
  obtain ⟨γ, b, hgen⟩ := halfplane_fan_has_zero_generator rays
    (realIncidentRays_cross_pos Γ C o hInv f hcenter hclosure hpoint hsub hcompact x hx)
    L (klein o - klein x) hLstrict hhalf
  let v := realIncidentGenerator Γ C o hInv f hcenter hclosure hpoint hsub x hx γ b
  have hLv : L v = 0 := hgen
  obtain ⟨ε, hε, hdisk, hgerms, hcover⟩ := exists_real_incident_common_chart_radius Γ C o hInv
    f hcenter hclosure hpoint hsub hcompact x hx
  obtain ⟨t, ht, ht1, hwNear⟩ := exists_small_segment_parameter (klein x) v ε hε
  let wK := klein x + t • v
  have hwNorm : ‖wK‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hdisk hwNear
  let w : ℍ := ⟨inverseKlein wK, inverseKlein_im_pos wK hwNorm⟩
  have hwK : klein w = wK := klein_inverseKlein wK hwNorm
  let j := realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub x hx γ
  let i := incidentGeneratorFace f j b
  have hopen := real_incident_generator_open_face Γ C o hInv f hcenter hclosure hpoint hsub
    hcompact x hx γ b w t ⟨ht, ht1⟩ hwK
  have hopen' : klein ((γ : Γ)⁻¹ • w) ∈ openSegment ℝ
      (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) := by
    rw [← cyclicTrueFace_open_eq (o := o) (f := f) (hcompact := hcompact)
      (hcenter := hcenter) i]
    exact hopen
  have hinvD : (γ : Γ)⁻¹ • w ∈ fundamentalDomain Γ C o :=
    (hpoint _).mpr ((face_isExtreme f _).1 (faceOpen_subset f hcompact _ hopen))
  have hwC : w ∈ C := by
    have h := hInv (γ : Γ) ((γ : Γ)⁻¹ • w) hinvD.2
    simpa only [smul_inv_smul] using h
  let S := klein '' C ∩ ball (klein x) ε
  let A : ℂ →ᴬ[ℝ] ℝ := L.toContinuousAffineMap - ContinuousAffineMap.const ℝ ℂ (L (klein x))
  have hA (y : ℂ) : A y = L (y - klein x) := by change L y - L (klein x) = _; rw [map_sub]
  have hAcenter : A (klein o) < 0 := by rw [hA]; exact hLstrict
  have hAx : A (klein x) = 0 := by rw [hA, sub_self, map_zero]
  have hAne : A.contLinear ≠ 0 := by
    intro he
    have hh := A.contLinear_map_vsub (klein o) (klein x)
    rw [he] at hh
    change 0 = A (klein o) - A (klein x) at hh
    linarith
  have hAS (y : ℂ) (hy : y ∈ S) : A y ≤ 0 := by
    have hh : y ∈ ⋃ a : incidentTiles Γ o x.val,
        ball (klein x) ε ∩ klein '' ((a : Γ) • fundamentalDomain Γ C o) := hcover ▸ hy
    obtain ⟨a, ha⟩ := mem_iUnion.mp hh
    have hcone := (hgerms a y ha.1).mp ha.2
    have hm : y - klein x ∈ ⋃ a : incidentTiles Γ o x.val,
        positiveCone (rays a).1 (rays a).2 := mem_iUnion.mpr ⟨a, hcone⟩
    rw [hhalf] at hm
    rwa [hA]
  have hwS : klein w ∈ S := ⟨⟨w, hwC, rfl⟩, hwK.symm ▸ hwNear⟩
  have hwZero : A (klein w) = 0 := by
    rw [hA, hwK]
    change L (klein x + t • v - klein x) = 0
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, hLv, mul_zero]
  have hwFrontS : klein w ∈ frontier S := supporting_zero_mem_frontier S A hAne hAS hwS hwZero
  have hwFront : w ∈ frontier C := by
    apply (mem_frontier_iff_notMem_interior hwC).mpr
    intro hi
    have hk : klein w ∈ interior (klein '' C) := by
      change w ∈ klein ⁻¹' interior (klein '' C)
      rw [preimage_interior_klein_image]; exact hi
    apply hwFrontS.2
    rw [interior_inter, isOpen_ball.interior_eq]
    exact ⟨hk, hwK.symm ▸ hwNear⟩
  have hinvFront : (γ : Γ)⁻¹ • w ∈ frontier C := by
    rw [← preimage_frontier Γ C hInv]
    change OrbitSurface.projection Γ ((γ : Γ)⁻¹ • w) ∈ frontier (imageDomain Γ C)
    rw [OrbitSurface.projection_smul]
    change w ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rwa [preimage_frontier Γ C hInv]
  refine ⟨γ, i, ?_, (γ : Γ)⁻¹ • w, hopen', hinvFront⟩
  have hj := realIncidentIndex_spec Γ C o hInv f hcenter hclosure hpoint hsub x hx γ
  cases b
  · exact Or.inl hj
  · exact Or.inr (by simpa only [realIncidentPoint, i, j, incidentGeneratorFace, ite_true,
      Equiv.apply_symm_apply] using hj)

end WP.Geometry.HyperbolicModel.ConvexDomain
