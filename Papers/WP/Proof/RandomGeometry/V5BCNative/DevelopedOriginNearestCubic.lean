import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinRoofSupport

/-! The three genuine original sites at a cubic point are globally nearest
among all original translated horocycles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The original developed cubic point is in the three corresponding closed
origin Voronoï cells, against all deck copies of the same physical cusp.
This is the all-deck inequality missing from the actual red-spine comparison. -/
theorem actual_cubic_origin_nearest_sites_all_deck (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    let D := R.geometry.atlas.chart v
    let p := Real.sin ab.1 / Real.sin (ab.1+ab.2)
    ∃ (g : Fin 3 → Deck Γ) (z : ℍ),
      z.re = p*Real.cos ab.2 ∧ z.im = p*Real.sin ab.2 ∧
      (∀ (j : Fin 3) (w : ℍ), cubicOriginHeight L j / (((D*cubicOriginFrame j)⁻¹) • w).im =
        1/((A⁻¹*(g j:PSL2)⁻¹) • w).im) ∧
      (∀ j : Fin 3, ((A⁻¹*(g j:PSL2)⁻¹) • (D • z)).im =
        ((A⁻¹*(g 2:PSL2)⁻¹) • (D • z)).im) ∧
      ∀ a : Deck Γ, ((A⁻¹*(a:PSL2)⁻¹) • (D • z)).im ≤ ((A⁻¹*(g 2:PSL2)⁻¹) • (D • z)).im := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ i A L D p
  let Δ := R.cusps.lift.group
  let A₀ := R.cusps.atlas.scaling (R.cusps.labels i)
  let S := finiteOriginKleinChart t R v
  let B := ((1:Δ):SL(2,ℝ))*S
  have hS : (QuotientGroup.mk S:PSL2) = D := finiteOriginKleinChart_mk t R v
  have hB : (QuotientGroup.mk B:PSL2) = D := by
    simp only [B,Subgroup.coe_one,one_mul,hS]
  obtain ⟨g,z,hzR,hzI,hSite,hEqual⟩ := actual_cubic_origin_equivalent_three_levels t R v ab hV
  obtain ⟨y,hyR,hyI,hh,hPlane⟩ := actual_finite_cubic_tile_plane_eq_support t R v ab hV S hS (1:Δ)
  have hyEq : y = z := UpperHalfPlane.ext (Complex.ext (hyR.trans hzR.symm) (hyI.trans hzI.symm))
  let Z := D • z
  have hZ : B • y = Z := by rw [hyEq,←mk_smul,hB]
  let h := cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • Z).im
  have hPos : 0 < h := by
    change 0 < cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • (B • y)).im at hh
    rw [hZ] at hh
    exact hh
  have hP : finiteOriginKleinAtlasPlane t R (v,(1:Δ)) = originKleinSupportPlane Z h := by
    change finiteOriginKleinTilePlane t R B = _
    change finiteOriginKleinTilePlane t R B = originKleinSupportPlane (B • y)
      (cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • (B • y)).im) at hPlane
    rw [hZ] at hPlane
    exact hPlane
  have hLevel : h = 1/((A⁻¹*(g 2:PSL2)⁻¹) • Z).im := by
    change cubicOriginHeight L 2/((B*triangleCornerSL 2)⁻¹ • Z).im = _
    rw [←mk_smul,QuotientGroup.mk_inv,QuotientGroup.mk_mul,hB,triangleCornerSL_mk,hSite]
  refine ⟨g,z,hzR,hzI,hSite,(hEqual _).mpr rfl,?_⟩
  intro a
  let d := R.cusps.lift.equivalence.symm a
  let M := A₀⁻¹*((d⁻¹:Δ):SL(2,ℝ))
  have hD : (QuotientGroup.mk (d:SL(2,ℝ)):PSL2) = (a:PSL2) := by
    rw [R.cusps.lift.projects,R.cusps.lift.equivalence.apply_symm_apply]
  have hM : (QuotientGroup.mk M:PSL2) = A⁻¹*(a:PSL2)⁻¹ := by
    change (QuotientGroup.mk (A₀⁻¹*(d:SL(2,ℝ))⁻¹):PSL2) = _
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv,QuotientGroup.mk_inv,hD]
  have hSupport : originKleinDecoration M ≤ originKleinSupportPlane Z h (originKleinPole M) := by
    rw [←hP]
    exact actual_origin_klein_deck_le_atlas_plane t R hN (v,(1:Δ)) d
  have hs := (originKleinDecoration_le_support_iff M Z hPos).mp hSupport
  rw [hLevel,←mk_smul,hM] at hs
  by_contra! hn
  exact hs.not_gt (one_div_lt_one_div_of_lt (UpperHalfPlane.im_pos _) hn)

end WP.V5.Brownian.BC
