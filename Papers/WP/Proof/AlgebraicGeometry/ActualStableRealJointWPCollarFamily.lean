import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCollarIntegral

/-! Control of total fibre energy over the compact stable base and moving ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

open Physical.Liouville

local notation "R" => ℝ × ℝ
local notation "Q" => Pieces.Orbits (domains hr)

/-- A piece of a logarithmic half collar. The same definition includes a full cusp.
The only constant in the data bounds the reference log norm. -/
structure CollarPatch (B : ℝ) where
  part : Set R
  measurable : MeasurableSet part
  inside : part ⊆ collarRegion
  logArea : R → ℝ
  reference : R → ℝ
  area_continuous : ContinuousOn logArea part
  reference_continuous : ContinuousOn reference part
  scale : ∀ p ∈ part, ‖reference p‖ ≤ B
  strip : Set ℂ
  develop : ℂ → ℂ
  holomorphic : DifferentiableOn ℂ develop strip
  upper : ∀ w ∈ strip, 0 < (develop w).im
  covers : ∀ p ∈ part, ∀ w : ℂ, 0 < w.re → w.re < 2 * p.1 → w ∈ strip
  metric : ∀ p ∈ part, PullMetric (logArea p) develop (logPosition p)

variable {B : ℝ} {ι : Type} [Fintype ι]

def CollarPatch.energy (C : CollarPatch B) :=
  ∫ p in C.part, collarDensity C.logArea C.reference p

theorem CollarPatch.estimate (C : CollarPatch B) (hB : 0 ≤ B) :
    IntegrableOn (collarDensity C.logArea C.reference) C.part ∧
      ‖C.energy‖ ≤ collarCap B :=
  collar_integral hB C.measurable C.inside C.area_continuous C.reference_continuous
    C.scale C.holomorphic C.upper C.covers C.metric

def fibreEnergy (K : Set R) (f : Q × R → ℝ) (a : ι → ℝ)
    (C : Q → ι → CollarPatch B) (q : Q) :=
  (∫ p in K, f (q, p)) + ∑ i, a i * (C q i).energy

theorem fibre_energy_bound (hB : 0 ≤ B) {K : Set R} (hk : IsCompact K)
    {f : Q × R → ℝ} (hf : ContinuousOn f (univ ×ˢ K))
    (a : ι → ℝ) (C : Q → ι → CollarPatch B) :
    ∃ M : ℝ, ∀ q, ‖fibreEnergy hr K f a C q‖ ≤ M := by
  let _ := actual_compact hr
  obtain ⟨N, hn⟩ := (isCompact_univ.prod hk).exists_bound_of_continuousOn hf
  refine ⟨(∫ _ : R in K, N) + ∑ i, ‖a i‖ * collarCap B, ?_⟩
  intro q
  apply (norm_add_le _ _).trans
  apply add_le_add
  · refine norm_integral_le_of_norm_le (integrableOn_const hk.measure_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with p hp
    exact hn _ ⟨mem_univ q, hp⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((C q i).estimate hB).2 (norm_nonneg _)

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
