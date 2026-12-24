import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreIntegral

/-! Choice-independent direct fibre potential and the inherited panel estimate. -/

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

variable {hr} (μ : SourceMetric hr) (U : Surface.UniformizesCurves hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville


def rawFinite (hx : x ∈ smoothOpen hr i) : Prop :=
  ∃ S : Sys, ∀ k, Integrable (rawDensity μ U hx S k)

def rawValue (i : Idx) (x : V) : ℝ := by
  classical
  exact deligneValue μ hW i x + 2 * π ^ 2 *
    if h : ∃ hx : x ∈ smoothOpen hr i, rawFinite μ U hx then
      ∑ k, ∫ z, rawDensity μ U h.choose h.choose_spec.choose k z
    else 0

theorem raw_formula (hx : x ∈ smoothOpen hr i) (S : Sys)
    (hs : ∀ k, Integrable (rawDensity μ U hx S k)) :
    rawValue μ U hW i x =
      deligneValue μ hW i x + 2 * π ^ 2 * ∑ k, ∫ z, rawDensity μ U hx S k z := by
  have h : ∃ hx : x ∈ smoothOpen hr i, rawFinite μ U hx := ⟨hx, S, hs⟩
  rw [rawValue, dite_eq_left h, raw_integral_iso μ U h.choose h.choose_spec.choose
    hx S (𝟙 _) h.choose_spec.choose_spec hs]

theorem raw_invariant (h : ∀ i, ∀ x, ∀ hx : x ∈ smoothOpen hr i, rawFinite μ U hx) :
    InvariantDifference hr 0 (rawValue μ U hW) := by
  intro a u hu hw
  let j := (charts hr).C.source a
  let l := (charts hr).C.target a
  let v := (charts hr).C.arrow a u
  have hv := (smooth_arrow hr a hu).mp hw
  obtain ⟨S, hs⟩ := h j u hw
  obtain ⟨T, ht⟩ := h l v hv
  obtain ⟨e⟩ := ((charts hr).comparison j l ⟨u, hw.1⟩ ⟨v, hv.1⟩).mpr ⟨a, rfl, rfl, hu, rfl⟩
  have hc := raw_integral_iso μ U hw S hv T (Groupoid.inv e) hs ht
  rw [raw_formula μ U hW hw S hs, raw_formula μ U hW hv T ht,
    add_sub_right_comm, deligneValue_invariant μ hW a u hu hw, add_sub_right_comm,
    hc]

theorem raw_finite_of_panels {κ : Type} [Fintype κ] {b : κ → ℂ → ℝ} (hb : ∀ j, Integrable (b j))
    (hx : x ∈ smoothOpen hr i) (S : Sys) (P : Panels (rawDensity μ U hx S) b) :
    rawFinite μ U hx ∧
      ‖rawValue μ U hW i x‖ ≤ ‖deligneValue μ hW i x‖ + 2 * π ^ 2 * ∑ j, ∫ z, b j z := by
  obtain ⟨hi,he⟩ := P.estimate (raw_measurable μ U hx S) hb
  refine ⟨⟨S, hi⟩, ?_⟩
  rw [raw_formula μ U hW hx S hi]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * π ^ 2 by positivity)]
  exact mul_le_mul_of_nonneg_left he (by positivity)


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
