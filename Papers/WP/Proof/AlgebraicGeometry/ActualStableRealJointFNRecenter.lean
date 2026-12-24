import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNAdapted

/-! Recentering a normal crossing chart drops precisely the nonvanishing coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}

open ComplexEtale.Crossing

namespace Coordinates

variable {U : Set (RealModel d)} {p : RealModel d} (C : Coordinates U p)

def value (x : RealModel d) := product C.axes (C.coord x)

theorem nonnegative (x : RealModel d) : 0 ≤ C.value x := Crossing.nonneg _ _

theorem zero {x : RealModel d} (he : x ∈ U ↔ ∀ j ∈ C.axes, C.coord x j ≠ 0)
    (hx : x ∉ U) : C.value x = 0 := by
  have h := mt he.mpr hx
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  exact Finset.prod_eq_zero hj (by simp [hj'])

theorem smooth_product {s : Finset (Fin d)} :
    ContDiff ℝ ∞ (product s) := by
  have he : product s = fun z => ∏ j ∈ s, Complex.normSq (z j) := by
    funext z
    simp [product,Complex.normSq_eq_norm_sq]
  rw [he]
  apply contDiff_prod
  intro j _
  simp only [Complex.normSq_apply]
  have hr : ContDiff ℝ ∞ (fun z : Model d => (z j).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ j)
  have hi : ContDiff ℝ ∞ (fun z : Model d => (z j).im) :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ j)
  exact (hr.mul hr).add (hi.mul hi)

theorem regular : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ω C.coord x ∧
    (fderiv ℝ C.coord x).IsInvertible ∧ (x ∈ U ↔ ∀ j ∈ C.axes, C.coord x j ≠ 0) := by
  have hi : (fderiv ℝ C.coord p).IsInvertible := ⟨C.linear,C.derivative.fderiv.symm⟩
  exact (C.smooth.eventually (by simp)).and
    (((C.smooth.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds).and C.exact_locus)

theorem recenter {x : RealModel d} (h : ContDiffAt ℝ ω C.coord x)
    (hi : (fderiv ℝ C.coord x).IsInvertible)
    (he : ∀ᶠ y in 𝓝 x, y ∈ U ↔ ∀ j ∈ C.axes, C.coord y j ≠ 0) :
    ∃ (D : Coordinates U x) (a : ℝ), 0 < a ∧ ∀ᶠ y in 𝓝 x, a * D.value y ≤ C.value y := by
  let s := C.axes.filter (fun j => C.coord x j = 0)
  let t := C.axes \ s
  have hs : s ⊆ C.axes := Finset.filter_subset _ _
  have hu (j) (hj : j ∈ t) : C.coord x j ≠ 0 :=
    fun e => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,e⟩)
  have hp : 0 < product t (C.coord x) :=
    Finset.prod_pos fun j hj => pow_pos (norm_pos_iff.mpr (hu j hj)) _
  have hc := (smooth_product (s := t)).continuous.continuousAt.comp h.continuousAt
  let a := product t (C.coord x) / 2
  have ha : 0 < a := half_pos hp
  have hv : ∀ᶠ y in 𝓝 x, a < product t (C.coord y) := hc.eventually (lt_mem_nhds (half_lt_self hp))
  obtain ⟨L,hL⟩ := hi
  let c := fun y => C.coord y - C.coord x
  have h' : ∀ᶠ y in 𝓝 x, y ∈ U ↔ ∀ j ∈ s, c y j ≠ 0 := by
    filter_upwards [he,hv] with y hy hv'
    rw [hy]
    constructor
    · intro hs j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
      simpa [c,h₂] using hs j h₁
    · intro hz j hj
      by_cases hjs : j ∈ s
      · simpa [c,(Finset.mem_filter.mp hjs).2] using hz j hjs
      intro e
      have h₀ : product t (C.coord y) = 0 :=
        Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hj,hjs⟩) (by simp [e])
      exact (ha.trans hv').ne' h₀
  refine ⟨⟨s,c,sub_self _,h.sub contDiffAt_const,L,?_,h'⟩,a,ha,?_⟩
  · rw [hL]
    exact (h.differentiableAt (by simp)).hasFDerivAt.sub_const _
  filter_upwards [hv] with y hy
  change a * product s (c y) ≤ product C.axes (C.coord y)
  have hc' : product s (c y) = product s (C.coord y) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [c,(Finset.mem_filter.mp hj).2]
  rw [hc',product,product,← Finset.prod_sdiff hs]
  exact mul_le_mul_of_nonneg_right hy.le (Crossing.nonneg _ _)

end Coordinates
end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
