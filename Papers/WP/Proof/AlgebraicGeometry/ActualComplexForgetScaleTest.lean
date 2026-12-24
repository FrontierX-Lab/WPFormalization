import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAxisScaled
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAxisValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetVerticalComposition

/-! A scheme-valued test vanishing on the vertical derivative factors through the collision. -/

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

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry Polynomial
local notation "P" => Scheme.Modules.pullback

variable {R : Type} [CommRing R] [Algebra ℂ R] (d : R)

theorem scale_test {T : Scheme.{0}} (x : T ⟶ aff R)
    (h : (P x).map (conormalMap (value (0 : R)) (value (0 : R))
      (scaleMap d) (𝟙 _) (scale_zero d)) = 0) :
    x ≫ value d = x ≫ value (0 : R) := by
  let f : R[X] →ₐ[R] R[X] :=
    aeval (C (BaseChange.scalarValue ℂ R (parameter d)) * Polynomial.X)
  have hf : f Polynomial.X = C d * Polynomial.X := by
    have hd : BaseChange.scalarValue ℂ R (parameter d) = d := Polynomial.eval₂_X _ _
    unfold f
    rw [aeval_X,hd]
  exact axis_value_zero d x (scaled_equation d f hf (scale_zero d) T x h)

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
