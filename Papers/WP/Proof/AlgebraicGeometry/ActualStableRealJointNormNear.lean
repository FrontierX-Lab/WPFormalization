import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNormDense

/-! Local extension is automatic away from the nodal fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr

local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "D" => subdivision D₀ U₀ V₀ (regular hr)

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative AtlasUnion WP.External.TopPairing
open Moving.FibreIntegral.Relative.Density Forget.Fibre.System

namespace Extension

local notation "d" => WP.dimension g n
local notation "I" => Index (families hr)

variable {i : Index (families hr)} {x : Model (WP.dimension g n)}

variable (μ : SourceMetric hr) {V : NormalWindows (frames hr)} (hV : AdaptedWindows V)

def Agrees (i : Index (families hr)) (x : Model d) (f : Model d → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧
    ∃ hy : y ∈ (domains hr i).coordinates.domain,
    ∀ _ : Smooth ((domains hr).curve i y).prestable.projection,
      f y = smoothNorm R₀ hy D₀ (atlas hr) (atlas hr₁) μ (forget hr) hV.geometric

theorem near_smooth (hx : x ∈ (domains hr i).coordinates.domain)
    (hs : Smooth ((domains hr).curve i x).prestable.projection) :
    ∃ f, 0 < f x ∧ Agrees hr μ hV i x f := by
  obtain ⟨T,A,g,t,hA,hsep,hg⟩ := norm_germ R₀ hx D₀ (atlas hr) (atlas hr₁) μ hV (forget hr)
  let U := V.patch i x hx
  let F := (Display.full g A t).potential
  let f := fun z => Real.exp (F z) / Complex.normSq (U.coeff z)
  refine ⟨f,div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr
    (U.window.nonzero (V.contains i x hx))),?_⟩
  unfold Agrees
  filter_upwards [hg,U.isOpen.eventually_mem (V.contains i x hx)] with y hy hu
  refine ⟨?_,U.inside hu,fun hs' => (hy (U.inside hu) hs').symm⟩
  have h₁ : ContDiffAt ℝ ∞ U.coeff y :=
    ((U.analytic _ hu).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun z => Complex.normSq (U.coeff z)) y := by
    simp only [Complex.normSq_eq_norm_sq]
    exact h₁.norm_sq ℂ
  exact (Display.full g A t).smooth.contDiffAt.exp.div h₂
    (Complex.normSq_pos.mpr (U.window.nonzero hu)).ne'

def AcrossNodes : Prop :=
  ∀ i x, x ∈ (domains hr i).coordinates.domain →
    ¬ Smooth ((domains hr).curve i x).prestable.projection →
    ∃ f, 0 < f x ∧ Agrees hr μ hV i x f

theorem all_centres (h : AcrossNodes hr μ hV)
    (i : I) (x : Model d) (hx : x ∈ (domains hr i).coordinates.domain) :
    ∃ f, 0 < f x ∧ Agrees hr μ hV i x f := by
  by_cases hs : Smooth ((domains hr).curve i x).prestable.projection
  · exact near_smooth hr μ hV hx hs
  exact h i x hx hs

end Extension
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
