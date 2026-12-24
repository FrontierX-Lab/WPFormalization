import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNAreaChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutJointLimit

/-! Threshold events for genuine regular chart maps, including approximation in the top density. -/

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


open Pieces

namespace Identification

variable (J : Identification g C)
  (α : Index (families hr) → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)
local notation "Idx" => Index (families hr)
local notation "X₀" => BorderedWP.MarkedClass P L

variable {m : ℕ} (W : (domains hr).FiniteCover m)
local notation "k" i:max => Cutoff.target (FiniteCover.piece W i)
local notation "ξ" => (fun i : Fin m => α (k i))

attribute [local instance] measurableAlt borelAlt

open Surgery

theorem regular_cut (h : J.RegularLoci hr F α) (ha : J.GoodFibres hr F α)
    (hα : ∀ i, Measurable (α (k i))) (η : ℕ → Primitive hr)
    (ht : ∀ i, ∀ᵐ z : V, (W.piece i).realWeight z ≠ 0 →
      Tendsto (fun j => (regular hr L (η j)).val.val (k i) z)
        atTop (𝓝 (α (k i) z)))
    (hb : ∀ i, ∃ b : V → ℝ, Integrable b ∧ ∀ j, ∀ᵐ z : V,
      ‖weightedDensity hr W (regular hr L (η j)) i z‖ ≤ b z)
    {κ : Type} [Fintype κ] {μ : κ → BorderedWP.Moduli P L → ℝ} {δ : ℕ → κ → ℝ}
    (hμ : ∀ i, Measurable (μ i)) (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ)))
    (a : κ → ℝ) :
    Tendsto (fun j => ∑ i, ∫ z, mask a (δ j) μ (J.regularPoint hr F O α (k i) z) *
      weightedDensity hr W (regular hr L (η j)) i z)
      atTop (𝓝 (ν (retained a μ)).toReal) := by
  let Ω j := regular hr L (η j)
  let β := derivativeDensity ξ
  have hβ (i) : Measurable (β i) :=
    (liouville_continuous (WP.dimension g n)).measurable.comp (hα i)
  let v := weighted (comparisons hr) W β
  have he (i : Fin m) : Integrable (v i) ∧
      Tendsto (fun j => ∫ x, ‖weightedDensity hr W (Ω j) i x - v i x‖) atTop (𝓝 0) := by
    obtain ⟨b, bi, bh⟩ := hb i
    apply dominated_error _ _ b (fun j => weightedDensity_integrable hr W (Ω j) i)
      (weighted_measurable _ _ hβ i) bi bh
    filter_upwards [ht i] with z hz
    let c := (W.normalized (comparisons hr) i).realWeight z
    simp_rw [weighted_eq]
    change Tendsto (fun j => c * localDensity hr W (Ω j) i z) atTop (𝓝 (c * β i z))
    by_cases hc : (W.piece i).realWeight z = 0
    · have hc' : c = 0 := by
        change (W.piece i).realWeight z / _ = 0
        rw [hc, zero_div]
      simp [hc']
    apply tendsto_const_nhds.mul
    simp_rw [fun b => chart_density hr W b i z hc]
    exact ((liouville_continuous _).continuousAt.tendsto).comp (hz hc)
  have hπ := J.regular_measurable hr F O α W h
  have hr' := J.regular_registration hr F O α W h ha
  exact mask_measure hπ (fun i => (he i).1) (registered_nonneg hr F O W hr')
    (measured hr F O W hπ hβ hr') (fun j => weightedDensity_integrable hr W (Ω j))
    (fun i => (he i).2) hμ hδ a

end Identification

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
