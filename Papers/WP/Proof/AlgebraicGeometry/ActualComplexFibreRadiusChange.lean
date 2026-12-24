import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRadiusCorrection

/-! Simultaneous shrinking at any number of zeroes and poles. The
residual vanishing on their disks follows from a holomorphic unit in
the other line. The ambient frame can have nonzero curvature. -/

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


variable {L : Slice ι}

omit [Fintype ι] in
theorem Slice.residual_at_unit (L : Slice ι) {i : ι} {z : ℂ} {m : ℂ → ℝ} {v : ℂ → ℂ}
    (hm : ContDiff ℝ ∞ m) (hc : L.omega i z = Plane.dd m z) (hv : AnalyticAt ℂ v z)
    (hn : v z ≠ 0) (he : ∀ᶠ w in 𝓝 z, L.first i w - m w = Real.log (Complex.normSq (v w))) :
    L.residual i z = 0 := by
  have h := Plane.harmonic (f := L.first i - m) ((L.smooth i).sub hm) (log_unit hv hn he)
  rw [Plane.sub (L.smooth i) hm] at h
  rw [Slice.residual,hc]
  exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm

structure Radii (L : Slice ι) (κ : Type) where
  patch : ι → κ → Patch
  sign : ι → κ → ℝ
  small : ι → κ → ℝ
  positive : ∀ i j, 0 < small i j
  le : ∀ i j, small i j ≤ (patch i j).radius
  unit : ∀ i j z, L.cover.wt i z ≠ 0 → sign i j ≠ 0 → z ∈ (patch i j).domain →
    ‖(patch i j).coord z‖ ≤ (patch i j).radius →
    ∃ (m : ℂ → ℝ) (v : ℂ → ℂ), ContDiff ℝ ∞ m ∧ L.omega i z = Plane.dd m z ∧
      AnalyticAt ℂ v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, L.first i w - m w = Real.log (Complex.normSq (v w))

namespace Radii

variable (A : Radii L κ)

def adjust (i : ι) (z : ℂ) :=
  L.second i z + ∑ j, A.sign i j * (A.patch i j).correction (A.small i j) z

omit [Fintype ι] in
theorem continuous (i : ι) : Continuous (A.adjust i) :=
  (L.continuous i).add (continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((A.patch i j).continuous_correction (A.positive i j) (A.le i j)))

omit [Fintype ι] in
theorem retain (i : ι) (z : ℂ) (hw : L.cover.wt i z ≠ 0) (hr : L.residual i z ≠ 0) :
    A.adjust i z = L.second i z := by
  rw [adjust,add_eq_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases he : A.sign i j = 0
  · rw [he,zero_mul]
  apply mul_eq_zero_of_right
  apply (A.patch i j).outside (A.positive i j) (A.le i j)
  intro h
  obtain ⟨m,v,hm,hc,hv,hn,hh⟩ := A.unit i j z hw he h.1 h.2
  exact hr (L.residual_at_unit hm hc hv hn hh)

def changed := L.replace A.adjust A.continuous

theorem equal : A.changed.height = L.height :=
  L.shrink A.adjust A.continuous A.retain

theorem resize {τ : Type} [Fintype τ] {U : Slice τ} (h : Match A.changed U) :
    Resize L U := .shrink A.adjust A.continuous A.retain h

end Radii

end Density

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
