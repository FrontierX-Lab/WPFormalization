import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneUnitVertical

/-! Regularization of a simple zero or pole in an arbitrary metric frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {z a : ℂ} {m f g h w Ω r : ℂ → ℝ} {R P S : ℝ} {b : ℂ → ℂ} {positive : Bool}

structure Branch (positive : Bool) (w m f : ℂ → ℝ) (a : ℂ) (P S : ℝ) : Prop where
  inner : 0 < P
  outer : P < S
  full : ∀ z ∈ closedBall a P, w =ᶠ[𝓝 z] 1
  outside : ∀ z ∈ tsupport w, P < ‖z - a‖ → ReadsUnit m f z
  regular : ∃ b : ℂ → ℂ, (∀ z ∈ closedBall a S, AnalyticAt ℂ b z ∧ b z ≠ 0) ∧
    ∀ z ∈ ball a S, P < ‖z - a‖ →
      f z = m z + Real.log (Complex.normSq (b z)) +
        (if positive then Real.log (Complex.normSq (z - a))
          else -Real.log (Complex.normSq (z - a)))

theorem Branch.correction (ha : Branch positive w m f a P S)
    (hm : ContDiff ℝ ∞ m) (hf : ContDiff ℝ ∞ f) (hΩ : Ω = dd m)
    (hR : 0 < R) (hP : R ≤ P) (hh : ∀ z ∈ closedBall a P, HarmonicAt h z)
    (hr : ∀ z ∈ tsupport w, r z = if positive then
        Radial.zeroForm R (z - a) ![1, Complex.I]
      else -Radial.zeroForm R (z - a) ![1, Complex.I]) :
    Correction w f h Ω r := by
  subst Ω
  obtain ⟨b,hb,he⟩ := ha.regular
  obtain ⟨g,hg,hg'⟩ := extend_regular hm hb
  refine disk_correction hf a hR hP ha.outer positive
    (fun z hz => ⟨ha.full z hz,hh z hz⟩)
    (fun z hz hn => (ha.outside z hz hn).vertical hm hf)
    hg (fun z hz => (hg' z (closedBall_subset_closedBall ha.outer.le hz)).1) ?_ hr
  intro z hz hn
  rw [he z hz hn,(hg' z (ball_subset_closedBall hz)).2]

theorem correction_outside (hm : ContDiff ℝ ∞ m) (hf : ContDiff ℝ ∞ f) (hΩ : Ω = dd m)
    (hu : ∀ z ∈ tsupport w, ReadsUnit m f z) (hr : ∀ z ∈ tsupport w, r z = 0) :
    Correction w f h Ω r := by
  refine no_correction fun z hz => ?_
  rw [hr z hz,hΩ,(hu z hz).vertical hm hf,sub_self]

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
