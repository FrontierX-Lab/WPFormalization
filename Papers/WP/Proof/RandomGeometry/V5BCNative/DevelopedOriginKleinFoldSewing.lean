import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinFoldPlane

/-! An original folded seam has the same plane in both actual deck copies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

/-- The actual folded neighbor on side 0/1 in the vertical cusp strip is
the original holonomy translate. The folded plane agrees on the full disk
because the translation preserves the original normalized cusp height. -/
theorem actual_finite_folded_partner_coplanar (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (j : Fin (t.val.1.numLeaves+1))
    (S : SL(2,ℝ)) (hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart (R.leafLabels j).val)
    (d : R.cusps.lift.group) (n : ℤ) :
    let B := (d:SL(2,ℝ))*S
    ∃ e : R.cusps.lift.group,
      (QuotientGroup.mk ((e:SL(2,ℝ))*S):PSL2) = QuotientGroup.mk (B*leafTranslationSL^n) ∧
      EqOn (finiteOriginKleinTilePlane t R B) (finiteOriginKleinTilePlane t R ((e:SL(2,ℝ))*S))
        (ball (0:ℂ) 1) := by
  intro B
  let Δ := R.cusps.lift.group
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let v := (R.leafLabels j).val
  let a : Deck Γ := ⟨foldGenerator R.geometry.atlas v,
    Subgroup.subset_closure ⟨v,(R.leafLabels j).property,rfl⟩⟩
  let e := R.cusps.lift.equivalence.symm (R.cusps.lift.equivalence d * a^n)
  let C := (e:SL(2,ℝ))*S
  have he : (QuotientGroup.mk (e:SL(2,ℝ)):PSL2) =
      (QuotientGroup.mk (d:SL(2,ℝ)):PSL2)*(foldGenerator R.geometry.atlas v)^n := by
    rw [R.cusps.lift.projects, R.cusps.lift.equivalence.apply_symm_apply]
    change ((R.cusps.lift.equivalence d:Deck Γ):PSL2)*(foldGenerator R.geometry.atlas v)^n = _
    rw [←R.cusps.lift.projects]
  have hPow : (QuotientGroup.mk (leafTranslationSL^n):PSL2) = leafTranslation^n :=
    (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))).map_zpow leafTranslationSL n
  have hFrame : (QuotientGroup.mk C:PSL2) = QuotientGroup.mk (B*leafTranslationSL^n) := by
    dsimp only [C,B]
    simp only [QuotientGroup.mk_mul,he,hPow,hS,foldGenerator]
    rw [show (R.geometry.atlas.chart (R.leafLabels j).val * leafTranslation *
        (R.geometry.atlas.chart (R.leafLabels j).val)⁻¹)^n =
      R.geometry.atlas.chart (R.leafLabels j).val * leafTranslation^n *
        (R.geometry.atlas.chart (R.leafLabels j).val)⁻¹ by
      exact conj_zpow]
    group
  let K : Subgroup PSL2 := {
    carrier := {g | ∀ z : ℍ, (g • z).im = z.im}
    one_mem' := by intro z; rw [one_smul]
    mul_mem' := by intro a b ha hb z; rw [mul_smul,ha,hb]
    inv_mem' := by
      intro a ha z
      have h := ha (a⁻¹ • z)
      rw [smul_inv_smul] at h
      exact h.symm }
  have hBase : leafTranslation ∈ K := by
    intro z
    change (unipotent 1 • z).im = z.im
    rw [unipotent_smul,UpperHalfPlane.vadd_im]
  have hAction (m : ℤ) (z : ℍ) : (leafTranslation^m • z).im = z.im :=
    (K.zpow_mem hBase m) z
  have hSame (z : ℍ) : (C⁻¹ • z).im = (B⁻¹ • z).im := by
    rw [←mk_smul C⁻¹,QuotientGroup.mk_inv,hFrame,QuotientGroup.mk_mul,
      hPow,mul_inv_rev,mul_smul,←zpow_neg,hAction,←QuotientGroup.mk_inv,mk_smul]
  refine ⟨e,hFrame,?_⟩
  intro q hq
  have h : ‖q‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hq
  let z : ℍ := ⟨inverseKlein q,inverseKlein_im_pos q h⟩
  have hz : klein z = q := klein_inverseKlein q h
  rw [←hz,actual_finite_folded_tile_plane_from_height t R j S hS d z,
    actual_finite_folded_tile_plane_from_height t R j S hS e z]
  rw [hSame z]

end WP.V5.Brownian.BC
