import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRegularIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCommonCutoff

/-! A fixed compactly supported scalar reading suffices across singular fibres. -/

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

def SmoothReadings (V : NormalWindows (frames hr)) : Prop :=
  ∀ i x (hx : x ∈ (domains hr i).coordinates.domain),
    ∀ (E : Excision (forget hr) μ) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → φ 0 = 0 →
      ∃ u : Model d → ℝ, ContDiff ℝ ∞ u ∧ ∀ᶠ y in 𝓝 x,
        ∀ (hy : y ∈ (domains hr i).coordinates.domain)
          (_ : Smooth ((domains hr).curve i y).prestable.projection)
          (hw : y ∈ (V.patch i x hx).domain) (b : ℝ),
          WeightedReading R₀ hy D₀ (atlas hr) (atlas hr₁) μ (forget hr) E hw φ b → b = u y

theorem across_readings (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    (hV : AdaptedWindows V) (a : SmoothReadings hr μ V) :
    AcrossNodes hr μ hV := by
  let _ := compact hr
  intro l z hz _
  let U := V.patch l z hz
  obtain ⟨E,φ,hφ,hk,h₀,hE⟩ :=
    common_norm R₀ hz D₀ (atlas hr) (atlas hr₁) μ hV (forget hr) hf
  obtain ⟨u,hu,he⟩ := a l z hz E φ hφ hk h₀
  let f := fun y => Real.exp (u y) / Complex.normSq (U.coeff y)
  refine ⟨f,div_pos (Real.exp_pos _) (Complex.normSq_pos.mpr
    (U.window.nonzero (V.contains l z hz))),?_⟩
  unfold Agrees
  filter_upwards [he,hE,U.isOpen.eventually_mem (V.contains l z hz)] with y hi hc hw
  have hd := U.inside hw
  refine ⟨?_,hd,?_⟩
  · have h₁ : ContDiffAt ℝ ∞ U.coeff y :=
      ((U.analytic _ hw).restrictScalars (𝕜 := ℝ)).contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun t => Complex.normSq (U.coeff t)) y := by
      simp only [Complex.normSq_eq_norm_sq]
      exact h₁.norm_sq ℂ
    exact hu.contDiffAt.exp.div h₂ (Complex.normSq_pos.mpr (U.window.nonzero hw)).ne'
  intro hs
  obtain ⟨hv,b,hb,hn⟩ := hc hd hs
  rw [hn,hi hd hs hv b hb]

theorem of_smooth_readings
    (h : 0 < WP.dimension g n → ∀ μ, FlatAtSites hr (forget hr).nodeLocus μ →
      ∀ (V : NormalWindows (frames hr)), AdaptedWindows V → SmoothReadings hr μ V) :
    GermForgetful g n :=
  of_node_metric hr fun hd m hf _ hV => across_readings hr m hf hV (h hd m hf _ hV)

end Extension
end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
