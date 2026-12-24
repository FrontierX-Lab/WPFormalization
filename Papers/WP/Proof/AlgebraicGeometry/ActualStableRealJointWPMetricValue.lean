import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricIntrinsic

/-! The actual Deligne anomaly defines a scalar with the correct logarithmic jump. -/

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

def finiteReading (hx : x ∈ smoothOpen hr i) : Prop :=
  ∃ S : Sys, ∀ k, Integrable (interiorDensity μ N hx S k)

def interiorValue (i : Idx) (x : V) : ℝ := by
  classical
  exact deligneValue μ hW i x + 2 * π ^ 2 *
    if h : ∃ hx : x ∈ smoothOpen hr i, finiteReading μ N hx then
      ∑ k, ∫ z, interiorDensity μ N h.choose h.choose_spec.choose k z
    else 0

theorem interior_formula (hx : x ∈ smoothOpen hr i) (S : Sys)
    (hs : ∀ k, Integrable (interiorDensity μ N hx S k)) :
    interiorValue μ N hW i x =
      deligneValue μ hW i x + 2 * π ^ 2 * ∑ k, ∫ z, interiorDensity μ N hx S k z := by
  have h : ∃ hx : x ∈ smoothOpen hr i, finiteReading μ N hx := ⟨hx, S, hs⟩
  rw [interiorValue, dite_eq_left h, interior_integral_iso μ N h.choose h.choose_spec.choose
    hx S (𝟙 _) h.choose_spec.choose_spec hs]

theorem interior_invariant (h : ∀ i, ∀ x, ∀ hx : x ∈ smoothOpen hr i, finiteReading μ N hx) :
    InvariantDifference hr 0 (interiorValue μ N hW) := by
  intro a u hu hw
  let j := (charts hr).C.source a
  let l := (charts hr).C.target a
  let v := (charts hr).C.arrow a u
  have hv := (smooth_arrow hr a hu).mp hw
  obtain ⟨S, hs⟩ := h j u hw
  obtain ⟨T, ht⟩ := h l v hv
  obtain ⟨e⟩ := ((charts hr).comparison j l ⟨u, hw.1⟩ ⟨v, hv.1⟩).mpr ⟨a, rfl, rfl, hu, rfl⟩
  have hc := interior_integral_iso μ N hw S hv T (Groupoid.inv e) hs ht
  rw [interior_formula μ N hW hw S hs, interior_formula μ N hW hv T ht,
    add_sub_right_comm, deligneValue_invariant μ hW a u hu hw, add_sub_right_comm,
    hc]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
