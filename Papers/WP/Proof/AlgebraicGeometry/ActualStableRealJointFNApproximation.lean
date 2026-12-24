import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNDominated
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegular

/-! Actual FN pushforwards and dominated convergence give the chart approximation. -/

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

def localDensity (Ω : FormTwo hr) (i : Fin m) (z : V) : ℝ :=
  (topForm hr Ω).val.val (W.piece i).target z (Pi.basisFun ℝ (Fin (2 * WP.dimension g n))) /
    (WP.dimension g n).factorial

theorem weighted_eq (Ω : FormTwo hr) (i : Fin m) (z : V) :
    weightedDensity hr W Ω i z =
      (W.normalized (comparisons hr) i).realWeight z * localDensity hr W Ω i z :=
  mul_div_assoc _ _ _

theorem chart (hπ : ∀ i, Measurable (π i)) (hδ : ∀ i, Measurable (δ i))
    (h : Registered hr F O W π δ) (η : ℕ → Primitive hr)
    (hl : ∀ i, ∀ᵐ z : V, (W.piece i).realWeight z ≠ 0 →
      Tendsto (fun j => localDensity hr W (regular hr L (η j)) i z) atTop (𝓝 (δ i z)))
    (hb : ∀ i, ∃ b : V → ℝ, Integrable b ∧
      ∀ j, ∀ᵐ z : V, ‖weightedDensity hr W (regular hr L (η j)) i z‖ ≤ b z) :
    ChartApproximation hr ν L := by
  let Ω j := regular hr L (η j)
  let v := weighted (comparisons hr) W δ
  have he (i : Fin m) : Integrable (v i) ∧
      Tendsto (fun j => ∫ x, ‖weightedDensity hr W (Ω j) i x - v i x‖) atTop (𝓝 0) := by
    obtain ⟨b,bi,bh⟩ := hb i
    apply dominated_error _ _ b (fun j => weightedDensity_integrable hr W (Ω j) i)
      (weighted_measurable _ _ hδ i) bi bh
    filter_upwards [hl i] with z hz
    let c := (W.normalized (comparisons hr) i).realWeight z
    simp_rw [weighted_eq]
    change Tendsto (fun j => c * localDensity hr W (Ω j) i z) atTop (𝓝 (c * δ i z))
    by_cases hc : (W.piece i).realWeight z = 0
    · have hc' : c = 0 := by
        change (W.piece i).realWeight z / _ = 0
        rw [hc, zero_div]
      simp [hc']
    exact tendsto_const_nhds.mul (hz hc)
  exact ⟨m,W,smoothCusp hr,smoothCuspLaw hr,Ω,fun j => regularLaw hr L (η j),π,v,hπ,
    fun i => (he i).1,registered_nonneg hr F O W h,measured hr F O W hπ hδ h,fun i => (he i).2⟩

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
