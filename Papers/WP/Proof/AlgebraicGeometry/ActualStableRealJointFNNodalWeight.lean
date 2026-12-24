import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRecenter

/-! Local functions vanishing quadratically in the node coordinates. -/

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

def Dominates (U : Set (RealModel d)) (p : RealModel d) (f : RealModel d → ℝ) : Prop :=
  ∃ (C : Coordinates U p) (a : ℝ), 0 < a ∧ ∀ᶠ y in 𝓝 p, a * C.value y ≤ f y

theorem Dominates.trans {U : Set (RealModel d)} {p : RealModel d}
    {f g : RealModel d → ℝ} (h : Dominates U p f) (he : ∀ᶠ y in 𝓝 p, f y ≤ g y) :
    Dominates U p g := by
  obtain ⟨C,a,ha,hf⟩ := h
  exact ⟨C,a,ha,(he.and hf).mono fun _ hy => hy.2.trans hy.1⟩

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

theorem local_weight (i : Idx) (p : V) (hp : p ∈ (charts hr).C.chart i) :
    ∃ f : V → ℝ, tsupport f ⊆ (charts hr).C.chart i ∧ HasCompactSupport f ∧
      ContDiff ℝ ∞ f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y, y ∉ smoothOpen hr i → f y = 0) ∧
        ∀ᶠ y in 𝓝 p, Dominates (smoothOpen hr i) y f := by
  obtain ⟨C⟩ := adapted hr i p hp
  have h := C.regular.and (((charts hr).C.chartOpen i).eventually_mem hp)
  obtain ⟨b,hb,hk,hd,hb₀,hb₁⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  let f := fun y => b y * C.value y
  have hsub : tsupport f ⊆ tsupport b :=
    closure_mono fun _ hy => left_ne_zero_of_mul hy
  refine ⟨f,fun _ hy => (hb (hsub hy)).2,IsCompact.of_isClosed_subset hk
    (isClosed_tsupport f) hsub,?_,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport b
    · exact hd.contDiffAt.mul
        (Coordinates.smooth_product.contDiffAt.comp y ((hb hy).1.1.of_le le_top))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
      change b x = 0 at hx
      simp [f,hx]
  · intro y
    exact mul_nonneg (hb₀ (Set.mem_range_self y)).1 (C.nonnegative _)
  · intro y hy
    by_cases hv : y ∈ tsupport b
    · exact mul_eq_zero_of_right _ (C.zero (hb hv).1.2.2 hy)
    · exact mul_eq_zero_of_left (notMem_tsupport_iff_eventuallyEq.mp hv).self_of_nhds _
  · have hv : (1:ℝ)/2 < b p := by rw [hb₁]; norm_num
    have he := hd.continuous.continuousAt.eventually (lt_mem_nhds hv)
    filter_upwards [C.regular,eventually_eventually_nhds.mpr C.exact_locus,
      eventually_eventually_nhds.mpr he] with x hx hx' hx''
    obtain ⟨D,a,ha,hD⟩ := C.recenter hx.1 hx.2.1 hx'
    refine ⟨D,1/2*a,by positivity,?_⟩
    filter_upwards [hD,hx''] with y hy hy'
    rw [mul_assoc]
    exact mul_le_mul (le_of_lt hy') hy (mul_nonneg ha.le (D.nonnegative y))
      (hb₀ (Set.mem_range_self y)).1

end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
