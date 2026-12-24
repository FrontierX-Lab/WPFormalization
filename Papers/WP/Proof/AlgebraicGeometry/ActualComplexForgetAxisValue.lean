import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAxisCotangent
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeIntrinsic

/-! The normal derivative of the explicit tail chart is its smoothing parameter. -/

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
open WP.Geometry.ModuleHomSheaf.UnitPullback

local notation "P" => Scheme.Modules.pullback

variable {R : Type} [CommRing R] (d : R)

theorem axis_value_zero {T : Scheme.{0}} (x : T ⟶ aff R)
    (hd : x.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv d) = 0) :
    x ≫ value d = x ≫ value (0 : R) := by
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R[X])).inv).mp
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,value,value,← Category.assoc,
    ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,← Scheme.ΓSpecIso_inv_naturality]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change x.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv
        (Polynomial.eval d (C r))) =
      x.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv
        (Polynomial.eval 0 (C r)))
    rw [eval_C,eval_C]
  change x.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv
        (Polynomial.eval d Polynomial.X)) =
    x.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv
        (Polynomial.eval (0 : R) Polynomial.X))
  rw [eval_X,eval_X,map_zero,map_zero]
  exact hd

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
