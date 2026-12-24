import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOpenEdgeQuotient
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedCubicEdge
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedPeriod

/-! The two open visits of an original cubic edge are disjoint throughout
the genuine root period, even when different points of the edge are used. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.Representation

/-- Even for different points of the open edge, the two original visits
have disjoint real abscissa sets modulo the exact original cusp period. -/
theorem actual_finite_open_cubic_edge_two_root_visits_disjoint (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (hW : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
    let D := (d:SL(2,ℝ))*finiteOriginKleinChart t R w
    let p := Real.sin ab.1 / Real.sin (ab.1+ab.2)
    let q := Real.sin ef.1 / Real.sin (ef.1+ef.2)
    ∃ (z y : ℍ) (δ σ : Δ),
      z.re = p*Real.cos ab.2 ∧ z.im = p*Real.sin ab.2 ∧
      y.re = q*Real.cos ef.2 ∧ y.im = q*Real.sin ef.2 ∧
      let S := P⁻¹*(δ:SL(2,ℝ))
      let T := inFrame P (σ:SL(2,ℝ))*S
      let U := B • z
      let V := D • y
      let E := {u : ℍ | klein u ∈ segment ℝ (klein U) (klein V) ∧ u ≠ U ∧ u ≠ V}
      ∀ u ∈ E, ∀ u' ∈ E, ∀ m : ℤ, (T • u').re ≠ (S • u).re+(m:ℝ) := by
  intro Δ P B D p q
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨z,y,δ,σ,hzr,hzi,hyr,hyi,_,hArc⟩ :=
    actual_finite_cubic_edge_root_red_arc t R hN v w ab ef hV hW j k hSide d
  obtain ⟨z',y',hzr',hzi',hyr',hyi',hInj⟩ :=
    actual_adjacent_open_cubic_edge_projection_injective t R hN v w ab ef hV hW j k hSide d
  have hz' : z' = z := UpperHalfPlane.ext (Complex.ext (hzr'.trans hzr.symm) (hzi'.trans hzi.symm))
  have hy' : y' = y := UpperHalfPlane.ext (Complex.ext (hyr'.trans hyr.symm) (hyi'.trans hyi.symm))
  subst z' y'
  let S := P⁻¹*(δ:SL(2,ℝ))
  let N := inFrame P (σ:SL(2,ℝ))
  let T := N*S
  obtain ⟨g,hg,hForm⟩ := finiteOriginUnitFrame_primitive t R
  refine ⟨z,y,δ,σ,hzr,hzi,hyr,hyi,?_⟩
  intro S' T' U V E u hu u' hu' m hRe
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
