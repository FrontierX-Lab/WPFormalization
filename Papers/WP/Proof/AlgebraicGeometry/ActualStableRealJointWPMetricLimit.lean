import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricSingularCuff

/-! Where domination is available, the intrinsic value equals the regularization limit. -/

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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

def dominated (hx : x ∈ smoothOpen hr i) (S : Sys) : Prop :=
  ∀ k, ∃ M : ℂ → ℝ, Integrable M ∧
    ∀ j, ∀ᵐ z, ‖variation μ (approximation N j) hx S k z‖ ≤ M z

theorem interior_limit (hx : x ∈ smoothOpen hr i) (S : Sys)
    (h : dominated μ N hx S) :
    Tendsto (fun j => deligneValue (approximation N j) hW i x) atTop
      (𝓝 (interiorValue μ N hW i x)) := by
  have h₀ : ∀ᵐ z ∂volume, z ≠ (0 : ℂ) := ae_iff.mpr (by simp)
  have hi (k : Fin S.size) : Integrable (interiorDensity μ N hx S k) := by
    obtain ⟨M, hm, hu⟩ := h k
    apply hm.mono' (interior_measurable μ N hx S k).aestronglyMeasurable
    filter_upwards [h₀, ae_all_iff.mpr hu] with z hz he
    obtain ⟨j, hj⟩ := (variation_stable μ N hx S k hz).exists
    rw [← hj]
    exact he j
  rw [interior_formula μ N hW hx S hi]
  have he j := (deligne_anomaly μ (approximation N j) hW hW hx S (isolates_marks S)).2
  simp_rw [he]
  refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_finsetSum _ ?_))
  intro k _
  obtain ⟨M, hm, hu⟩ := h k
  refine tendsto_integral_of_dominated_convergence M
    (fun j => (variation_continuous μ (approximation N j) hx S k).aestronglyMeasurable)
    hm hu ?_
  filter_upwards [h₀] with z hz
  exact tendsto_const_nhds.congr' ((variation_stable μ N hx S k hz).mono fun _ e => e.symm)

theorem approximation_value
    (h : ∀ i, ∀ x, ∀ hx : x ∈ smoothOpen hr i, ∃ S, dominated μ N hx S) :
    limitingValue (approximation N) hW = interiorValue μ N hW := by
  funext i x
  by_cases hx : x ∈ smoothOpen hr i
  · obtain ⟨S, hS⟩ := h i x hx
    exact (interior_limit μ N hW hx S hS).limUnder_eq
  have hy : ¬ ∃ hu : x ∈ smoothOpen hr i, finiteReading μ N hu := fun h => hx h.choose
  rw [interiorValue, dite_eq_right hy, mul_zero, add_zero, deligneValue, dite_eq_right hx]
  unfold limitingValue
  simp only [deligneValue, dite_eq_right hx]
  exact tendsto_const_nhds.limUnder_eq

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
