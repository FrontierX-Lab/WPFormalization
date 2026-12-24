import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOpenOrdinaryEdgeSites
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedOrdinaryArcs
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedOccurrenceSeparation

/-! An open ordinary dual edge embeds in the original quotient and its two
open visits are disjoint modulo its original root period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.Representation

/-- Every original open dual edge injects in the realized finite quotient.
This also holds for the full open ray of an ordinary folded leaf. -/
theorem actual_finite_open_ordinary_dual_edge_projection_injective (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let p := finiteOriginKleinDualCenter t R (v,d)
    let q := finiteOriginKleinDualCenter t R (w,d)
    Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ)
      {z : ℍ | klein z ∈ segment ℝ p q ∧ klein z ≠ p ∧ klein z ≠ q} := by
  intro Δ p q
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let C := R.cusps.atlas.scaling (R.cusps.labels i)
  let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
  let pole (e : Δ) := originKleinPole (M e)
  obtain ⟨a,b,_,_,hNe,hEdge⟩ := actual_finite_open_ordinary_dual_edge_exactly_two_sites t R hN v w j k hSide d
  intro x hx u hu he
  obtain ⟨γ,hγ⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Δ x u).mp he
  have hAct : (γ:SL(2,ℝ)) • x = u := hγ
  have hM (e : Δ) : M (γ*e) = M e*(γ:SL(2,ℝ))⁻¹ := by
    simp only [M,Subgroup.coe_inv,Subgroup.coe_mul,mul_inv_rev,mul_assoc]
  have hHeight (e : Δ) : (M (γ*e) • u).im = (M e • x).im := by
    rw [←hAct,hM,mul_smul,inv_smul_smul]
  have hPole (e : Δ) : pole (γ*e) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ:SL(2,ℝ))) (pole e) := by
    change originKleinPole (M (γ*e)) = _
    rw [hM,originKleinPole_precompose]
  obtain ⟨hxMax,hxEq⟩ := hEdge x hx.1 hx.2.1 hx.2.2
  obtain ⟨huMax,huEq⟩ := hEdge u hu.1 hu.2.1 hu.2.2
  have hMapped (e : Δ) (hEq : (M e • x).im = (M a • x).im) :
      pole (γ*e) = pole a ∨ pole (γ*e) = pole b := by
    apply (huEq (γ*e)).mp
    apply le_antisymm (huMax (γ*e))
    have hOne := hHeight (γ⁻¹*a)
    rw [show γ*(γ⁻¹*a) = a by group] at hOne
    rw [hOne,hHeight,hEq]
    exact hxMax (γ⁻¹*a)
  have ha := hMapped a rfl
  have hb := hMapped b ((hxEq b).mpr (.inr rfl))
  rw [hPole] at ha hb
  have hγ₀ : γ = 1 := actual_origin_deck_preserves_two_poles_eq_one t R a b γ hNe ha hb
  simpa only [hγ₀,Subgroup.coe_one,one_smul] using hAct


/-- The root abscissas of the two open visits of one original edge stay
disjoint modulo the unit period, including for distinct points of a leaf ray. -/
theorem actual_finite_open_ordinary_dual_edge_two_root_visits_disjoint (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let p := finiteOriginKleinDualCenter t R (v,d)
    let q := finiteOriginKleinDualCenter t R (w,d)
    ∃ δ σ : Δ,
      let S := P⁻¹*(δ:SL(2,ℝ))
      let T := inFrame P (σ:SL(2,ℝ))*S
      let E := {z : ℍ | klein z ∈ segment ℝ p q ∧ klein z ≠ p ∧ klein z ≠ q}
      ∀ z ∈ E, ∀ u ∈ E, ∀ m : ℤ, (T • u).re ≠ (S • z).re+(m:ℝ) := by
  intro Δ P p q
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨δ,σ,_,hArc⟩ := actual_finite_ordinary_seam_root_red_arcs t R hN v w j k hSide d
  have hInj := actual_finite_open_ordinary_dual_edge_projection_injective t R hN v w j k hSide d
  let S := P⁻¹*(δ:SL(2,ℝ))
  let N := inFrame P (σ:SL(2,ℝ))
  let T := N*S
  obtain ⟨g,hg,hForm⟩ := finiteOriginUnitFrame_primitive t R
  refine ⟨δ,σ,?_⟩
  intro S' T' E u hu u' hu' m hRe
  let r := S • u
  let s := T • u'
  have hFront₀ : r ∈ frontier (originHeightCell Δ P) := (hArc u hu.1).1
  have hFront₁ : s ∈ frontier (originHeightCell Δ P) := by
    change (N*S) • u' ∈ _
    rw [mul_smul]
    exact (hArc u' hu'.1).2.2.1
  have hIm₀ : r.im = originRedHeight Δ P r.re := by
    rwa [frontier_originHeightCell_eq_red_graph Δ P g hg hForm] at hFront₀
  have hIm₁ : s.im = originRedHeight Δ P s.re := by
    rwa [frontier_originHeightCell_eq_red_graph Δ P g hg hForm] at hFront₁
  have hIm : s.im = r.im := by
    change s.re = r.re+(m:ℝ) at hRe
    rw [hIm₀,hIm₁,hRe,originRedHeight_int_periodic Δ P g hg hForm]
  have hShift : s = (m:ℝ) +ᵥ r := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change s.re = ((m:ℝ) +ᵥ r).re
      rw [UpperHalfPlane.vadd_re,add_comm]
      exact hRe
    · change s.im = ((m:ℝ) +ᵥ r).im
      rw [UpperHalfPlane.vadd_im]
      exact hIm
  have hP : P • s = (g^m:Δ) • (P • r) := by
    rw [hShift]
    have h := framed_parabolic_zpow P g 1 hForm m r
    rw [mul_one] at h
    change P • ((m:ℝ) +ᵥ r) = ((((g^m):Δ):SL(2,ℝ))) • (P • r)
    rw [Subgroup.coe_zpow]
    exact h.symm
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
  have hPr : P • r = δ • u := by
    change P • ((P⁻¹*(δ:SL(2,ℝ))) • u) = (δ:SL(2,ℝ)) • u
    rw [mul_smul,smul_inv_smul]
  have hPs : P • s = σ • (δ • u') := by
    change P • ((inFrame P (σ:SL(2,ℝ)) * (P⁻¹*(δ:SL(2,ℝ)))) • u') =
      (σ:SL(2,ℝ)) • ((δ:SL(2,ℝ)) • u')
    simp only [inFrame,mul_smul,smul_inv_smul]
  have hProj : π u = π u' := by
    have he := congrArg π hP
    dsimp only [π] at he
    simp only [hPs,hPr,WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul] at he
    exact he.symm
  have he := hInj hu hu' hProj
  have hDistinct := (hArc u hu.1).2.2.2.2 m
  change (N • (S • u)).re ≠ (S • u).re+(m:ℝ) at hDistinct
  apply hDistinct
  change ((N*S) • u').re = (S • u).re+(m:ℝ) at hRe
  rwa [←he,mul_smul] at hRe

end WP.V5.Brownian.BC
