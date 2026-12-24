import Papers.WP.Proof.AlgebraicGeometry.ActualPencilParameterPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTraceDenominator

/-! Tangent dimension of the actual unmarked pencil parameter space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent


open PencilGrad PencilGrad.Table PencilGrad.Table.Carrier
open scoped TensorProduct

theorem parameter_dimension {m g : ℕ} (a : param m g →ₐ[ℂ] ℂ)
    (h : ∀ x : ℂ, Nonempty (PowerBasis ℂ
      (Carrier ((universal_good (weight m g) none).map a.toRingHom)
        (MvPolynomial.eval (fun i : Bool => if i then 1 else x)))))
    (hu : IsReduced (Carrier ((universal_good (weight m g) none).map a.toRingHom)
        (MvPolynomial.eval (fun i : Bool => if i then 0 else 1)))) :
    finrank ℂ (PencilSlice.tangent (algebraMap ℂ (param m g)) a.toRingHom) =
      2 * (m + 2 * g) + (m * (2 + m) + g * (3 + (m * 2 + g))) := by
  let hc := pointTable_good a
  let B := Carrier hc (affine ℂ)
  have : IsReduced (Carrier hc (infinity ℂ)) := hu
  have H := weighted_of_infinity hc
  let : Algebra ℂ B := Algebra.compHom B (algebraMap ℂ ℂ[X])
  have : IsScalarTower ℂ ℂ[X] B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [tangent_dimension a (basis hc (affine ℂ)) rfl (chart_unit _ _) (chart_product _ _)]
  obtain ⟨d, hd, hn, D⟩ := H.denominator
  let S := ℂ[X] ⧸ Ideal.span {d}
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp hn)
  have : Module.Finite ℂ S := Module.Finite.of_basis (AdjoinRoot.powerBasis hd.ne_zero).basis
  obtain ⟨p, hp, ⟨e⟩⟩ := reduced_presentation hc (fun x => by rw [atValue_eq]; exact h x)
    hd.ne_zero
  exact weighted_dimension hd D (Reduction.quotient B d) hp e (chart_unit _ _) H

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
