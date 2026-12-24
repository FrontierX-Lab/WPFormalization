import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetVerticalTangent

/-! Real transversality of the collision section on the oriented vertical line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Collision

variable {P : Pieces Y d} {Q : Pieces Z e}
    (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)

theorem real_vertical [∀ i, LocallyOfFiniteType (Y i).ground]
    [∀ i, LocallyOfFiniteType (Z i).ground] (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (R : P.Pairs) (S : Q.Pairs) (i : Index Z) {x : RealModel e}
    (hx : x ∈ (realDiagram S).chart i) (t : Fin n)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i (complexify e x)) ⟶ C)
    (h : (F.derivative R S t).coord i x = 0) (a : ℂ) :
    ∃ v : RealModel e, fderiv ℝ (F.chartMap i) x v = 0 ∧
      fderiv ℝ ((F.derivative R S t).coord i) x v = a := by
  have hz : complexify e x ∈ (Q i).coordinates.domain := hx
  obtain ⟨w,hw,hne⟩ := F.vertical hr hY hZ i hz t u h
  let y := fderiv ℂ (F.density i t) (complexify e x) w
  let b := a / y
  let v := (complexify e).symm (b • w)
  have hv : complexify e v = b • w := (complexify e).apply_symm_apply _
  have ha := ((F.analytic i _ hz).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
    (complexify e).hasFDerivAt
  have hb := (complexify d).symm.hasFDerivAt.comp x ha
  have hc := ((F.analytic_density i t _ hz).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
    (complexify e).hasFDerivAt
  refine ⟨v,?_,?_⟩
  · rw [chartMap,hb.fderiv]
    change (complexify d).symm (fderiv ℂ (F.onChart i) (complexify e x) (complexify e v)) = 0
    rw [hv,map_smul,hw,smul_zero,map_zero]
  change fderiv ℝ (F.density i t ∘ complexify e) x v = a
  rw [hc.fderiv]
  change fderiv ℂ (F.density i t) (complexify e x) (complexify e v) = a
  rw [hv,map_smul,smul_eq_mul]
  exact div_mul_cancel₀ a hne

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
