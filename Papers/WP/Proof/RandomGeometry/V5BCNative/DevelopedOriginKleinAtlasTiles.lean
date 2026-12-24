import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTriangleNeighborhood
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualAtlasDepth
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualAtlasCover
import Papers.WP.Proof.Geometry.CompactConvexTrueFaces

/-! The actual tile cover and its disjoint interiors in the original Klein disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CyclicReroot
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

/-- Fixed SL representatives of the given atlas charts. Their ideal actions
depend only on the original projective charts. -/
def finiteOriginKleinChart (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v : Vertex (.inl t.val)) : SL(2,ℝ) := Classical.choose
  (QuotientGroup.mk_surjective (R.geometry.atlas.chart v))

theorem finiteOriginKleinChart_mk (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (v : Vertex (.inl t.val)) :
    (QuotientGroup.mk (finiteOriginKleinChart t R v):PSL2) = R.geometry.atlas.chart v :=
  Classical.choose_spec (QuotientGroup.mk_surjective _)

/-- The exact three ideal vertices of a named original atlas lift. -/
def finiteOriginKleinTileCorner (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3) : ℂ :=
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((a.2:SL(2,ℝ))*finiteOriginKleinChart t R a.1))
    (triangleKleinCorner j)

/-- The finite part of the closed triangle in the same actual Klein disk. -/
def finiteOriginKleinAtlasTile (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) : Set ℂ :=
  ball (0:ℂ) 1 ∩ convexHull ℝ (range (finiteOriginKleinTileCorner t R a))

private theorem klein_range_actual : range klein = ball (0:ℂ) 1 := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z
  · intro h
    exact ⟨kleinHomeomorph.symm ⟨q,h⟩,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨q,h⟩)⟩

theorem finiteOriginKleinAtlasTile_eq_image (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) :
    finiteOriginKleinAtlasTile t R a = klein '' ((fun z : ℍ =>
      ((R.cusps.lift.equivalence a.2):PSL2) • (R.geometry.atlas.chart a.1 • z)) '' triangleRegion) := by
  let B := (a.2:SL(2,ℝ))*finiteOriginKleinChart t R a.1
  have he (z : ℍ) : B • z =
      ((R.cusps.lift.equivalence a.2):PSL2) • (R.geometry.atlas.chart a.1 • z) := by
    rw [←mk_smul,QuotientGroup.mk_mul,R.cusps.lift.projects,
      finiteOriginKleinChart_mk,mul_smul]
  change _ = klein '' ((fun z => _) '' triangleRegion)
  simp only [←he]
  rw [sl_image_triangleRegion_eq_klein_preimage_hull,image_preimage_eq_inter_range,
    klein_range_actual,inter_comm]
  rfl

/-- The original lifted Klein tiles cover the exact open disk. -/
theorem finiteOriginKleinAtlasTiles_cover (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (q : ℂ) (hq : q ∈ ball (0:ℂ) 1) :
    ∃ a : Vertex (.inl t.val) × R.cusps.lift.group, q ∈ finiteOriginKleinAtlasTile t R a := by
  let z := kleinHomeomorph.symm ⟨q,hq⟩
  have hz : klein z = q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨q,hq⟩)
  obtain ⟨v,p,γ,hv⟩ := actual_finite_atlas_cover t R z
  let a := R.cusps.lift.equivalence.symm γ
  refine ⟨(v,a),?_⟩
  rw [finiteOriginKleinAtlasTile_eq_image]
  refine ⟨z,⟨p.val,p.property,?_⟩,hz⟩
  rw [R.cusps.lift.equivalence.apply_symm_apply]
  exact hv.symm

/-- True disjoint interiors on the same deck and triangle indices transported
by the original open Klein chart. -/
theorem finiteOriginKleinAtlasTiles_interiors_disjoint (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    Pairwise fun a b : Vertex (.inl t.val) × R.cusps.lift.group =>
      Disjoint (interior (finiteOriginKleinAtlasTile t R a))
        (interior (finiteOriginKleinAtlasTile t R b)) := by
  intro a b hne
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let f : (Vertex (.inl t.val) × R.cusps.lift.group) → Vertex (.inl t.val) × Deck Γ :=
    fun p => (p.1,R.cusps.lift.equivalence p.2)
  have hf : Function.Injective f := by
    intro x y h
    apply Prod.ext
    · exact congrArg (fun p : Vertex (.inl t.val) × Deck Γ => p.1) h
    · apply R.cusps.lift.equivalence.injective
      exact congrArg (fun p : Vertex (.inl t.val) × Deck Γ => p.2) h
  have hDis := actual_finite_atlas_interiors_disjoint t R (hf.ne hne)
  apply Set.disjoint_left.mpr
  intro q hA hB
  obtain ⟨z,_,rfl⟩ := interior_subset (finiteOriginKleinAtlasTile_eq_image t R a ▸ hA)
  rw [finiteOriginKleinAtlasTile_eq_image] at hA hB
  have ht (a : Vertex (.inl t.val) × R.cusps.lift.group) :
      klein z ∈ interior (klein '' ((fun x : ℍ => ((f a).2:PSL2) •
        (R.geometry.atlas.chart a.1 • x)) '' triangleRegion)) →
        z ∈ (fun x : ℍ => ((f a).2:PSL2) • (R.geometry.atlas.chart a.1 • x)) ''
          interior triangleRegion := by
    intro h
    let F : ℍ ≃ₜ ℍ := Homeomorph.smul (((f a).2:PSL2)*R.geometry.atlas.chart a.1)
    have hF (x : ℍ) : F x = ((f a).2:PSL2) • (R.geometry.atlas.chart a.1 • x) := by
      change (((f a).2:PSL2)*R.geometry.atlas.chart a.1) • x = _
      rw [mul_smul]
    have h' : z ∈ klein ⁻¹' interior (klein '' (F '' triangleRegion)) := by
      change klein z ∈ interior (klein '' (F '' triangleRegion))
      simpa only [hF] using h
    rw [preimage_interior_klein_image,←F.image_interior] at h'
    simpa only [hF] using h'
  exact Set.disjoint_left.mp hDis (ht a hA) (ht b hB)

theorem finiteOriginKleinAtlasTile_convex (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) :
    Convex ℝ (finiteOriginKleinAtlasTile t R a) :=
  (convex_ball (0:ℂ) 1).inter (convex_convexHull ℝ _)

end WP.V5.Brownian.BC
