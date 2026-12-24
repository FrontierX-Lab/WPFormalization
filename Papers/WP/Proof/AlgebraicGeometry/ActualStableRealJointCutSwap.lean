import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNAreaChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMeasurable

/-! Critical charts contribute zero to the masked physical density in the limit. -/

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

theorem swap_point {η : ℕ → Primitive hr} (hp : ∀ i, Measurable (J.point hr F O i))
    (h : J.RegularLoci hr F α)
    (he : ∀ i, ∀ z ∈ smoothOpen hr i, ∀ᶠ j in atTop,
      (regular hr L (η j)).val.val i z = α i z)
    (hb : ∀ i, ∃ b : V → ℝ, Integrable b ∧ ∀ j, ∀ᵐ z : V,
      ‖weightedDensity hr W (regular hr L (η j)) i z‖ ≤ b z)
    {κ : Type} [Fintype κ] {μ : κ → BorderedWP.Moduli P L → ℝ} (δ : ℕ → κ → ℝ)
    (hμ : ∀ i, Measurable (μ i)) (a : κ → ℝ) (i : Fin m) :
    let v := fun j => weightedDensity hr W (regular hr L (η j)) i
    Tendsto (fun j => (∫ z, mask a (δ j) μ (J.points hr F O W i z) * v j z) -
      ∫ z, mask a (δ j) μ (J.regularPoint hr F O α (k i) z) * v j z)
      atTop (𝓝 0) := by
  intro v
  obtain ⟨B, h₀B, hB⟩ := mask_bound a μ
  obtain ⟨b, bi, bh⟩ := hb i
  let p := J.points hr F O W i
  let q := J.regularPoint hr F O α (k i)
  let V₁ := fun j z => mask a (δ j) μ (p z) * v j z
  let V₂ := fun j z => mask a (δ j) μ (q z) * v j z
  have hv (j) : Integrable (v j) := weightedDensity_integrable hr W _ _
  have hi₁ (j) : Integrable (V₁ j) :=
    mask_integrable (fun r => (hμ r).comp (hp (k i))) (hv j) a (δ j)
  have hi₂ (j) : Integrable (V₂ j) :=
    mask_integrable (fun r => (hμ r).comp (J.regular_measurable hr F O α W h i))
      (hv j) a (δ j)
  change Tendsto (fun j => (∫ z, V₁ j z) - ∫ z, V₂ j z) _ _
  simp_rw [← integral_sub (hi₁ _) (hi₂ _)]
  rw [← integral_zero (α := V) (μ := volume) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun z => B * b z + B * b z)
    (fun j => ((hi₁ j).sub (hi₂ j)).aestronglyMeasurable)
    ((bi.const_mul _).add (bi.const_mul _)) ?_ ?_
  · intro j
    filter_upwards [bh j] with z hz
    have bound (y) : ‖mask a (δ j) μ y * v j z‖ ≤ B * b z := by
      rw [norm_mul]
      exact mul_le_mul (hB _ _) hz (norm_nonneg _) h₀B
    exact (norm_sub_le _ _).trans (add_le_add (bound _) (bound _))
  filter_upwards [smooth_full hr (W.piece i)] with z hz
  apply tendsto_nhds_of_eventually_eq
  by_cases hc : (W.piece i).realWeight z = 0
  · have h₀ : (W.normalized (comparisons hr) i).realWeight z = 0 := by
      change (W.piece i).realWeight z / _ = 0
      rw [hc, zero_div]
    exact Eventually.of_forall fun j => by
      simp only [V₁, V₂, v, weighted_eq, h₀, zero_mul, mul_zero, sub_zero]
  have hs := (hz ((W.piece i).supportReal hc)).2
  by_cases hn : liouville (α (k i) z) = 0
  · filter_upwards [he _ _ hs] with j hj
    have ht : v j z = 0 := by
      unfold v
      rw [weighted_eq, chart_density hr W _ _ _ hc, hj, hn, mul_zero]
    simp [V₁, V₂, ht]
  have heq : p z = q z :=
    (J.point_eq hr F O hs).trans (J.regularPoint_eq hr F O α ⟨hs, hn⟩).symm
  exact Eventually.of_forall fun _ => by simp [V₁, V₂, heq]

end Identification

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
