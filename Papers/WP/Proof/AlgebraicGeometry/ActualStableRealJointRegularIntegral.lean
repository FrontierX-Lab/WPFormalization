import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNodalMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWideExcision

/-! Smoothness of the regular integral suffices to construct the forgetful current. -/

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

open Forget.Fibre.Passage

variable (μ : SourceMetric hr) {V : NormalWindows (frames hr)}

def RegularIntegral (V : NormalWindows (frames hr)) : Prop :=
  ∀ i x (hx : x ∈ (domains hr i).coordinates.domain),
    ¬ Smooth ((domains hr).curve i x).prestable.projection →
    ∀ E : Excision (forget hr) μ, (∀ᶠ y in 𝓝 x, ∀ hy : y ∈ (V.patch i x hx).domain, E.Clears hy) →
    ∃ u : Model d → ℝ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y ∧
      ∀ (hy : y ∈ (domains hr i).coordinates.domain)
        (_ : Smooth ((domains hr).curve i y).prestable.projection)
        (hw : y ∈ (V.patch i x hx).domain) (b : ℝ),
        WideExcised R₀ hy D₀ (atlas hr) (atlas hr₁) μ (forget hr) E hw b → b = u y

theorem across_regular (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    (hV : AdaptedWindows V) (a : RegularIntegral hr μ V) :
    AcrossNodes hr μ hV := by
  let _ := compact hr
  intro l z hz hn
  obtain ⟨B,hB,M,hM,_⟩ := hV l z hz
  let U := V.patch l z hz
  obtain ⟨E,hE⟩ := excise (forget hr) R₀ μ hf hz hM (V.contains l z hz)
  obtain ⟨u,hu⟩ := a l z hz hn E hE
  let f := fun y => Real.exp (u y) / Complex.normSq (U.coeff y)
  refine ⟨f,div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr
    (U.window.nonzero (V.contains l z hz))),?_⟩
  unfold Agrees
  filter_upwards [hu,hE,U.isOpen.eventually_mem (V.contains l z hz)] with y hy hc hw
  have hd := U.inside hw
  refine ⟨?_,hd,?_⟩
  · have h₁ : ContDiffAt ℝ ∞ U.coeff y :=
      ((U.analytic _ hw).restrictScalars (𝕜 := ℝ)).contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun t => Complex.normSq (U.coeff t)) y := by
      simp only [Complex.normSq_eq_norm_sq]
      exact h₁.norm_sq ℂ
    exact hy.1.exp.div h₂ (Complex.normSq_pos.mpr (U.window.nonzero hw)).ne'
  intro hs
  have hg := hM.geometric y hw
  have he := wide_excised R₀ hd D₀ (atlas hr) (atlas hr₁) μ hw hg (forget hr) E (hc hw)
  rw [smoothNorm_eq R₀ hd D₀ (atlas hr) (atlas hr₁) μ (forget hr) hV.geometric hg,
    hy.2 hd hs hw _ he]

theorem of_regular_integral
    (h : 0 < WP.dimension g n → ∀ μ, FlatAtSites hr (forget hr).nodeLocus μ →
      ∀ (V : NormalWindows (frames hr)), AdaptedWindows V → RegularIntegral hr μ V) :
    GermForgetful g n :=
  of_node_metric hr fun hd m hf _ hV => across_regular hr m hf hV (h hd m hf _ hV)

end Extension
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
