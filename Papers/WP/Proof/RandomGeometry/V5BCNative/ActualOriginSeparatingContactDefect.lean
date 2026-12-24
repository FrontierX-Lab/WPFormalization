import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDeterminantAnalytic
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSeparatingTwistAnalytic

/-! The original marked groups supply analytic four-contact defect curves along actual
separating coordinates whose fixed chamber carries the original origin cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- The actual separating marked FN twist has analytic relative lower rows for all four
original site words, using the same physical frame for the origin cusp in the fixed chamber. -/
theorem actual_origin_four_contact_defect_separating_twist_analytic
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (F : ClassicalFNCoordinates D) (i : Fin (pantsDimension g n))
    (hSep : SeparatingPresentation.{0} (D.sides i)) (ρ : MarkedRepresentation P) (o : Fin n)
    (hFixedCusp : P.generator o ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (Q : SL(2, ℝ))
    (hOrigin : ρ.val.hom (P.generator o) = (QuotientGroup.mk (Q * unipotent 1 * Q⁻¹) : PSL2))
    (a : Fin 4 → Deck R.val) :
    ∃ (σ : ℝ → MarkedRepresentation P) (M : ℝ → Fin 4 → SL(2, ℝ)),
      (∀ t, (F.chart (toMarkedClass (σ t))).val =
        ((F.chart (toMarkedClass ρ)).val.1,
          fun j => (F.chart (toMarkedClass ρ)).val.2 j + if j = i then t else 0)) ∧
      (∀ t, (σ t).val.hom (P.generator o) = (QuotientGroup.mk (Q * unipotent 1 * Q⁻¹) : PSL2)) ∧
      (∀ t j, (QuotientGroup.mk (M t j) : PSL2) =
        (QuotientGroup.mk Q⁻¹ : PSL2) * (σ t).val.hom (a j)⁻¹) ∧
      AnalyticOnNhd ℝ (fun t => actualOriginFourContactDefect (M t)) univ := by
  obtain ⟨σ,hCoordinates,hFixed,hWords⟩ :=
    actual_separating_fn_twist_word_analytic_lift F i hSep ρ
  have hL (j : Fin 4) := hWords (a j)⁻¹
  choose L hProj hAnalytic using hL
  let M (t : ℝ) (j : Fin 4) := Q⁻¹ * L j t
  refine ⟨σ,M,hCoordinates,fun t => ?_,fun t j => ?_,?_⟩
  · exact (hFixed t ⟨P.generator o,hFixedCusp⟩).trans hOrigin
  · change (QuotientGroup.mk (Q⁻¹ * L j t) : PSL2) = _
    rw [QuotientGroup.mk_mul,hProj]
  · apply actual_origin_four_contact_defect_analyticOnNhd
    intro k j t _
    change AnalyticAt ℝ (fun s => (Q⁻¹ * L k s) 1 j) t
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    exact (analyticAt_const.mul (hAnalytic k 0 j t)).add
      (analyticAt_const.mul (hAnalytic k 1 j t))

end WP.V5.Brownian.BC
