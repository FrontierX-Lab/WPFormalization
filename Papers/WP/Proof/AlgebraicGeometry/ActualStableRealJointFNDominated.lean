import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPositive

/-! Weighted densities have the correct sign, and dominated local errors vanish in L¹. -/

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

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


variable {m : ℕ} (W : (domains hr).FiniteCover m)
  {π : Fin m → RealModel (WP.dimension g n) → BorderedWP.Moduli P L}
  {δ : Fin m → RealModel (WP.dimension g n) → ℝ}

theorem registered_nonneg (h : Registered hr F O W π δ) (i : Fin m) :
    0 ≤ᵐ[volume] weighted (comparisons hr) W δ i := by
  have hn (a : ℕ) : ∀ᵐ y : V, π i y ∈ BorderedWP.forgetMarking P L '' O.domain a →
      0 ≤ weighted (comparisons hr) W δ i y := by
    rw [← region_image F O a]
    exact (h a).some.nonneg i
  filter_upwards [ae_all_iff.mpr hn] with y hy
  have hy' : π i y ∈ ⋃ a, BorderedWP.forgetMarking P L '' O.domain a := by
    rw [O.cover]
    exact mem_univ _
  obtain ⟨a,ha⟩ := mem_iUnion.mp hy'
  exact hy a ha

theorem dominated_error {d : ℕ} (u : ℕ → RealModel d → ℝ) (v b : RealModel d → ℝ)
    (hu : ∀ j, Integrable (u j)) (hv : Measurable v) (hb : Integrable b)
    (hle : ∀ j, ∀ᵐ x : RealModel d, ‖u j x‖ ≤ b x)
    (hl : ∀ᵐ x : RealModel d, Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    Integrable v ∧ Tendsto (fun j => ∫ x, ‖u j x - v x‖) atTop (𝓝 0) := by
  have hn : ∀ᵐ x : RealModel d, ‖v x‖ ≤ b x := by
    filter_upwards [hl,ae_all_iff.mpr hle] with x hx hx'
    exact le_of_tendsto hx.norm (Eventually.of_forall hx')
  have hi := hb.mono' hv.aestronglyMeasurable hn
  refine ⟨hi,?_⟩
  rw [← integral_zero (α := RealModel d) (μ := volume) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun x => b x + b x)
    (fun j => ((hu j).sub hi).norm.aestronglyMeasurable) (hb.add hb)
  · intro j
    filter_upwards [hle j,hn] with x hx hx'
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add hx hx')
  filter_upwards [hl] with x hx
  simpa only [Pi.sub_apply, sub_self, norm_zero] using
     (hx.sub (tendsto_const_nhds (x := v x))).norm

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
