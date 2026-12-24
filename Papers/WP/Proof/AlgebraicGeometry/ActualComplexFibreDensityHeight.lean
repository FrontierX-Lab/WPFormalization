import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensity

/-! Both the plane-test model of the Dirichlet energy and the supported
relative expression reduce to the integral of a single disk density. -/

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


open MeasureTheory

namespace Density

variable {ι κ : Type} [Fintype ι] [Fintype κ]

structure Slice (ι : Type) where
  cover : Partition ι
  first : ι → ℂ → ℝ
  second : ι → ℂ → ℝ
  omega : ι → ℂ → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (first i)
  continuous : ∀ i, Continuous (second i)
  curvature : ∀ i, Continuous (omega i)

namespace Slice

variable (L : Slice ι)

def residual (i : ι) (z : ℂ) := L.omega i z - hessian Radial.J (L.first i) 1 Complex.I z

def value (i : ι) (z : ℂ) := L.first i z * L.omega i z + L.second i z * L.residual i z

omit [Fintype ι] in
theorem cont (i : ι) : Continuous (L.residual i) := by
  have hJ (u : ℂ) : Radial.J (Radial.J u) = -u := by
    change Complex.I * (Complex.I * u) = -u
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  exact (L.curvature i).sub ((hessian_closed hJ (L.smooth i)).smooth _ _).continuous

omit [Fintype ι] in
theorem integrand (i : ι) : Continuous (L.value i) :=
  ((L.smooth i).continuous.mul (L.curvature i)).add ((L.continuous i).mul (L.cont i))

def height := L.cover.integral L.value

theorem split : L.height =
    (∑ i, ∫ z, L.cover.wt i z * (L.first i z * L.omega i z)) +
    ∑ i, ∫ z, L.cover.wt i z * (L.second i z * L.residual i z) := by
  unfold height Partition.integral
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi (h : ℂ → ℝ) (hh : Continuous h) : Integrable (fun z => L.cover.wt i z * h z) :=
    ((L.cover.continuous i).mul hh).integrable_of_hasCompactSupport (L.cover.compact i).mul_right
  simp only [value,mul_add]
  exact integral_add (hi _ ((L.smooth i).continuous.mul (L.curvature i)))
    (hi _ ((L.continuous i).mul (L.cont i)))

theorem equal {L : Slice ι} {U : Slice κ} (h : Transfer L.cover U.cover L.value U.value) :
    L.height = U.height :=
  h.integral L.integrand U.integrand

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {K : Plane.Cover ι} (T : Plane.Tests K V) (s t : V)
    {Ω : ι → ℂ → ℝ} (hΩ : ∀ i, Continuous (Ω i))

def plane : Slice ι where
  cover := ⟨fun i => K.weight i i, fun i => (K.smooth i i).continuous,K.compact⟩
  first := T.value t
  second := T.value s
  omega := Ω
  smooth := T.smooth t
  continuous i := (T.smooth s i).continuous
  curvature := hΩ

theorem plane_height (hn : ∀ i z, 0 ≤ K.weight i i z) :
    (plane T s t hΩ).height = (T.energy hΩ).height s t := by
  rw [split, Energy.height, T.test _ hn]
  rfl

variable {d : ℕ} (R : Regular ι (Model d)) (y : Model d)

omit [Fintype ι] in
theorem restrict_compact (i : ι) : HasCompactSupport (restrict y (R.wt i)) := by
  have hc : IsCompact (tsupport (R.wt i)) := (R.cutoff i).compact
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
  intro z hz
  exact ⟨(y,z),subset_closure hz,rfl⟩

def regular : Slice ι where
  cover := ⟨fun i => restrict y (R.wt i), fun i =>
    (R.cutoff i).smooth.continuous.comp (continuous_const.prodMk continuous_id),
    restrict_compact R y⟩
  first i := restrict y (R.first i)
  second i := restrict y (R.second i)
  omega i := restrict y (R.curvature i)
  smooth i := (R.fst i).comp (contDiff_const.prodMk contDiff_id)
  continuous i := (R.snd i).continuous.comp (continuous_const.prodMk continuous_id)
  curvature i := (R.curv i).continuous.comp (continuous_const.prodMk continuous_id)

theorem regular_height : (regular R y).height = R.height y := by
  rw [split]
  simp only [regular,residual,restrict_hessian y (ContinuousLinearMap.id ℝ (Model d)) (R.fst _),
    Regular.height,Regular.term,Regular.other,Regular.residual,Pi.mul_apply,
    Pi.sub_apply,push,restrict]

end Slice

end Density

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
