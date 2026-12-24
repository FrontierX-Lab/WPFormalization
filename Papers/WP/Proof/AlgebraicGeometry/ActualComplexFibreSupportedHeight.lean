import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreWindowHeight

/-! Compare the regular height with a genuine plane energy by reading
the two functions and the curvature only where the corresponding weight
is nonzero. Omitted disks may surround nodes or flat sectors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol


namespace FibreIntegral.Relative

variable {d : ℕ} {p : Model d} {f g : Model d → ℝ}

open MeasureTheory

variable {ι κ V : Type} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module ℝ V]
    (R : Regular ι (Model d)) (y : Model d)
    {K : Plane.Cover κ} (T : Plane.Tests K V) (s t : V)
    {Ω : κ → ℂ → ℝ} (hΩ : ∀ i, Continuous (Ω i)) (hn : ∀ i z, 0 ≤ K.weight i i z)

structure Supported (R : Regular ι (Model d)) (y : Model d)
    (T : Plane.Tests K V) (s t : V) (Ω : κ → ℂ → ℝ) where
  index : ι ↪ κ
  flat : ∀ j ∉ Set.range index, ∀ z, z ∈ tsupport (K.weight j j) →
    Ω j z = 0 ∧ hessian Radial.J (T.value t j) 1 Complex.I z = 0
  weight : ∀ i, K.weight (index i) (index i) = restrict y (R.wt i)
  values : ∀ i z, K.weight (index i) (index i) z ≠ 0 →
    T.value t (index i) z = R.first i (y,z) ∧
    T.value s (index i) z = R.second i (y,z) ∧ Ω (index i) z = R.curvature i (y,z)

namespace Supported

variable {R y T s t} (h : Supported R y T s t Ω)

omit [Fintype ι] in
theorem residual (i : ι) (z : ℂ) (hz : K.weight (h.index i) (h.index i) z ≠ 0) :
    T.residual Ω t (h.index i) z = R.residual i (y,z) := by
  have he : T.value t (h.index i) =ᶠ[𝓝 z] restrict y (R.first i) := by
    filter_upwards [(K.smooth _ _).continuous.continuousAt.eventually_ne hz] with w hw
    exact (h.values i w hw).1
  rw [Plane.Tests.residual, (h.values i z hz).2.2, Relative.congr _ he,
    restrict_hessian y (ContinuousLinearMap.id ℝ (Model d)) (R.fst i)]
  rfl

include hn h in
theorem level : R.height y = (T.energy hΩ).height s t := by
  rw [flat_height T s t hΩ hn h.index h.flat, Regular.height]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    unfold push
    apply integral_congr_ae
    filter_upwards with z
    change R.wt i (y,z) * (R.first i (y,z) * R.curvature i (y,z)) = _
    rw [show R.wt i (y,z) = K.weight (h.index i) (h.index i) z from
      (congrFun (h.weight i) z).symm]
    by_cases hz : K.weight (h.index i) (h.index i) z = 0
    · rw [hz,zero_mul,zero_mul]
    rw [(h.values i z hz).1, (h.values i z hz).2.2]
  · apply Finset.sum_congr rfl
    intro i _
    unfold push
    apply integral_congr_ae
    filter_upwards with z
    change R.wt i (y,z) * (R.second i (y,z) * R.residual i (y,z)) = _
    rw [show R.wt i (y,z) = K.weight (h.index i) (h.index i) z from
      (congrFun (h.weight i) z).symm]
    by_cases hz : K.weight (h.index i) (h.index i) z = 0
    · rw [hz,zero_mul,zero_mul]
    rw [(h.values i z hz).2.1, h.residual i z hz]

end Supported

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
