import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionReal
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDenseOpenAE
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDenseOpen

/-! The real forgetful map has full rank almost everywhere on every source chart. -/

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

open MeasureTheory SmoothingDensity

namespace Submersion

theorem chart_smooth {X : Scheme.{0}} {p : X ⟶ k} (C : LocalChart p d) : Smooth p := by
  have ht : Smooth (scalar d) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth ℂ (MvPolynomial (Fin d) ℂ)))
  let _ := C.etale
  rw [← C.base]
  infer_instance

theorem ae_smooth (P : Pieces Y d) (hY : chartAtlas Y) (i : Index Y) :
    ∀ᵐ x : RealModel d, complexify d x ∈ (P i).coordinates.domain →
      (P i).coordinates.point (complexify d x) (IsLocalRing.closedPoint ℂ) ∈
        good (P.family i).family := by
  let _ : Smooth (P.family i).ground := chart_smooth (P i).coordinates
  let _ : IsAffine (P i).B := (P i).affine
  exact ae_open (P i).coordinates _ (dense hY (P.family i) (chart P hY i))

end Submersion

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P)

theorem rank_ae (hr : 2 < 2 * g + n) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (S : Q.Pairs) (i : Index Z) :
    ∀ᵐ x : RealModel e, x ∈ (realDiagram S).chart i →
      Function.Surjective (fderiv ℝ (F.chartMap i) x) := by
  filter_upwards [Submersion.ae_smooth Q hZ i] with x hx h
  exact F.rank_open hr hY hZ i _ (good_smooth (Q.family i).family) h (hx h)

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
