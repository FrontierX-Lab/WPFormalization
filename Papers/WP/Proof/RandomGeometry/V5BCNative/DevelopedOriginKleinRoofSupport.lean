import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinRoof

/-! The global roof gives the all-deck supporting inequality on the actual origin sites. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private def finiteOriginKleinAtlasAffine (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) : ℂ →ᵃ[ℝ] ℝ :=
  let P := finiteOriginKleinAtlasPlane t R a
  (ContinuousAffineMap.const ℝ ℂ (P 0) +
    (P 1-P 0) • Complex.reCLM.toContinuousAffineMap +
    (P Complex.I-P 0) • Complex.imCLM.toContinuousAffineMap).toAffineMap

private theorem finiteOriginKleinAtlasAffine_apply (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group)
    (q : ℂ) :
    finiteOriginKleinAtlasAffine t R a q = finiteOriginKleinAtlasPlane t R a q := by
  let P := finiteOriginKleinAtlasPlane t R a
  change P 0+(P 1-P 0)*q.re+(P Complex.I-P 0)*q.im = P q
  simp only [P,finiteOriginKleinAtlasPlane,finiteOriginKleinTilePlane,kleinTrianglePlane,
    orient,cross,Complex.sub_re,Complex.sub_im,
    Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    div_eq_mul_inv]
  ring

/-- Each genuine atlas plane supports the global roof on the whole original open disk. -/
theorem finiteOriginKleinAtlasPlane_supports_roof_all (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) (q : ℂ) (hq : q ∈ ball (0:ℂ) 1) :
    finiteOriginKleinRoof t R q ≤ finiteOriginKleinAtlasPlane t R a q := by
  let P := finiteOriginKleinAtlasAffine t R a
  obtain ⟨z,hz⟩ := finiteOriginKleinAtlasTile_interior_nonempty t R a
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hzD : z ∈ ball (0:ℂ) 1 := (interior_subset hz).1
  have hOn : EqOn (finiteOriginKleinRoof t R) P (ball (0:ℂ) 1 ∩ ball z r) := by
    intro w hw
    exact (finiteOriginKleinRoof_eq_plane_all t R a w (hball hw.2)).trans
      (finiteOriginKleinAtlasAffine_apply t R a w).symm
  have he := WP.Geometry.le_affine_of_concaveOn_of_eq_near
    (finiteOriginKleinRoof_concaveOn_all t R) P hzD hr hOn q hq
  simpa only [P,finiteOriginKleinAtlasAffine_apply] using he

/-- Every actual origin site is a true corner of some actual atlas lift.
Use one original corner and transport it around the same unit-cusp orbit. -/
theorem actual_origin_klein_site_is_tile_corner (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : R.cusps.lift.group) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let M := A⁻¹*((a⁻¹:R.cusps.lift.group):SL(2,ℝ))
    ∃ b : Vertex (.inl t.val) × R.cusps.lift.group,
      originKleinPole M = finiteOriginKleinTileCorner t R b 0 := by
  intro i A M
  let Δ := R.cusps.lift.group
  let v := rootVertex (.inl t.val)
  let C := finiteOriginKleinChart t R v
  obtain ⟨S,d,hS,hPole,_⟩ := actual_finite_origin_site_klein_corner t R v 0 (Or.inl (by decide))
  let M₀ := A⁻¹*((d⁻¹:Δ):SL(2,ℝ))
  let b := a*d⁻¹
  have hMk : (QuotientGroup.mk S:PSL2) = QuotientGroup.mk (C*triangleCornerSL 0) := by
    rw [QuotientGroup.mk_mul,finiteOriginKleinChart_mk,triangleCornerSL_mk]
    exact hS
  have hhI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_eq_norm]
  have hBase : originKleinPole M₀ =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ C) (triangleKleinCorner 0) := by
    rw [show originKleinPole M₀ =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I from hPole,
      slKleinAction_eq_of_mk_eq_closed _ _ hMk hhI,
      slKleinAction_mul_closed _ _ hhI,triangleCornerSL_klein_I]
  have hM : M₀*(b:SL(2,ℝ))⁻¹ = M := by
    simp only [M₀,M,b,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hq : triangleKleinCorner 0 ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm 0).le
  refine ⟨(v,b),?_⟩
  rw [←hM,originKleinPole_precompose,hBase]
  exact (slKleinAction_mul_closed _ _ hq).symm

/-- Every original deck decoration is below the affine plane of any real
atlas tile. This is the global supporting-face comparison. -/
theorem actual_origin_klein_deck_le_atlas_plane_all (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) (d : R.cusps.lift.group) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let M := A⁻¹*((d⁻¹:R.cusps.lift.group):SL(2,ℝ))
    originKleinDecoration M ≤ finiteOriginKleinAtlasPlane t R a (originKleinPole M) := by
  intro i A M
  obtain ⟨b,hPole⟩ := actual_origin_klein_site_is_tile_corner t R d
  let P := finiteOriginKleinAtlasPlane t R a
  let Q := finiteOriginKleinAtlasPlane t R b
  let V := {q | Q q ≤ P q}
  have hClosed : IsClosed V := isClosed_le (finiteOriginKleinAtlasPlane_continuous t R b)
    (finiteOriginKleinAtlasPlane_continuous t R a)
  have hsub : finiteOriginKleinAtlasTile t R b ⊆ V := by
    intro q hq
    have he := finiteOriginKleinAtlasPlane_supports_roof_all t R a q hq.1
    rw [finiteOriginKleinRoof_eq_plane_all t R b q hq] at he
    exact he
  have hCl := (closure_minimal hsub hClosed) (finiteOriginKleinTileCorner_mem_closure_tile t R b 0)
  change Q (finiteOriginKleinTileCorner t R b 0) ≤ P (finiteOriginKleinTileCorner t R b 0) at hCl
  have he : Q (finiteOriginKleinTileCorner t R b 0) =
      finiteOriginKleinWeight t R (finiteOriginKleinTileCorner t R b 0) :=
    finiteOriginKleinTilePlane_eval t R _ 0
  rw [←hPole,finiteOriginKleinWeight_at_site t R d] at he
  rw [←hPole,he] at hCl
  exact hCl

theorem finiteOriginKleinAtlasPlane_supports_roof (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) (q : ℂ) (hq : q ∈ ball (0:ℂ) 1) :
    finiteOriginKleinRoof t R q ≤ finiteOriginKleinAtlasPlane t R a q :=
  finiteOriginKleinAtlasPlane_supports_roof_all t R a q hq

theorem actual_origin_klein_deck_le_atlas_plane (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (a : Vertex (.inl t.val) × R.cusps.lift.group) (d : R.cusps.lift.group) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let M := A⁻¹*((d⁻¹:R.cusps.lift.group):SL(2,ℝ))
    originKleinDecoration M ≤ finiteOriginKleinAtlasPlane t R a (originKleinPole M) :=
  actual_origin_klein_deck_le_atlas_plane_all t R a d

end WP.V5.Brownian.BC
