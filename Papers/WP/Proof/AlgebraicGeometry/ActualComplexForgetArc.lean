import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.PowerSeries.Inverse
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRealVerticalTangent

/-! The constant and tangent coefficients of a formal arc as actual scheme maps. -/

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

namespace Fibre

open Tail SepTree.Cutting

namespace Arc

open PencilSlice

open PowerSeries

abbrev R := PowerSeries ℂ
abbrev A := Spec (CommRingCat.of R)
abbrev pi : A ⟶ k := Spec.algebraMap ℂ R
abbrev aug : R →+* ℂ := constantCoeff
abbrev o : k ⟶ A := sp aug

theorem opi : o ≫ pi = 𝟙 _ := by
  rw [o,pi,sp,Spec.algebraMap,← Spec.map_comp,← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => constantCoeff_C _))

theorem closed : o (IsLocalRing.closedPoint ℂ) = IsLocalRing.closedPoint R := by
  let _ : IsLocalHom (CommRingCat.ofHom aug).hom :=
    .of_surjective _ (fun r => ⟨C r,constantCoeff_C _⟩)
  exact Spec_closedPoint (f := CommRingCat.ofHom aug)

def first : R →+* Jet.dual where
  toFun f := (constantCoeff f,PowerSeries.coeff 1 f)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_add' f g := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  map_mul' f g := TrivSqZeroExt.ext (map_mul _ _ _) (by
    simp [PowerSeries.coeff_mul,
      show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} from by decide,
      coeff_zero_eq_constantCoeff_apply,mul_comm])

abbrev step : Jet.D ⟶ A := sp first

theorem red : Jet.red ≫ step = o := by
  rw [step,Jet.red,← sp_comp]
  rfl

theorem base : step ≫ pi = Jet.base := by
  change sp first ≫ sp (algebraMap ℂ R) = sp _
  rw [← sp_comp]
  apply congrArg sp
  exact RingHom.ext fun z =>
    TrivSqZeroExt.ext (constantCoeff_C _)
      (PowerSeries.coeff_C_of_ne_zero (a := z) (by decide : 1 ≠ 0))

theorem kernel : RingHom.ker aug = Ideal.span {(PowerSeries.X : R)} := by
  ext f
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,X_dvd_iff]

end Arc

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
