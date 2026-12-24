import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDeterminant

/-! Assemble the actual scalar and its fibre symbols from local analytic section data. -/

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
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


open Relative

def PairingRealization {d : ℕ} (w : Model d → ℝ) (x : Model d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (C : Relative.Cover ι (Hermitian.J d) x)
    (φ : ι → Model d × ℂ → ℝ) (a : ι → Model d × ℂ → ℂ)
    (σ τ : Relative.Field C) (c : Model d → ℂ)
    (hs : ∀ i, ContDiff ℝ ∞ (φ i))
    (h : ∀ i z, locus C i z → Charts (φ i) (a i) (x, z))
    (he : ∀ i j z, z ∈ (C.change i j).coord.source →
      Overlap (C.change i j).F (a i) (a j) (x, z)),
    (∀ i z, (x, z) ∈ tsupport (C.weight i i) →
      FrameMetric (φ i) (σ.val i) (x, z) ∨ FrameMetric (φ i) (τ.val i) (x, z)) ∧
    AnalyticAt ℂ c x ∧ c x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, pairingWeight hs h he σ τ y = w y + Real.log (Complex.normSq (c y))) ∧
    ∀ i z, 0 ≤ C.weight i i (x, z)

def NormRealization (W : Idx → Model d₀ → ℝ) : Prop :=
  ∀ i, ∀ x ∈ smoothOpen hr i, PairingRealization (Real.log ∘ W i) (c₀ x)

theorem realized_symbol {d : ℕ} {w : Model d → ℝ} {x : Model d}
    (h : PairingRealization w x) :
    ∃ (S : Relative.Symbol w x) (φ : S.Index → Model d × ℂ → ℝ),
      letI := S.finite
      Hyperbolic S.curvature φ ∧ ∀ i z, 0 ≤ S.cover.weight i i (x, z) := by
  obtain ⟨ι,t,C,φ,a,σ,τ,c,hs,ha,he,hp,hc,hn,hw,hq⟩ := h
  let _ := t
  have ht := transition_of_charts ha he
  have hf := metric_sections hp
  let S := metricSymbol (h := w) hs ht hf hc hn hw
  exact ⟨S,φ,canonical_hyperbolic complex_square hs ht
    (fun i z hz => metric_of_chart (ha i z hz)),hq⟩

variable {hr} {W : Index (families hr) → Model (WP.dimension g n) → ℝ}

theorem realized_symbols (h : NormRealization hr W) : LocalSymbols hr W := by
  intro i x hx
  obtain ⟨S,_⟩ := realized_symbol (h i x hx)
  exact ⟨S⟩

def realizedScalar (hn : DeterminantNorm hr W) (h : NormRealization hr W) :
    Scalar hr (fun _ => 0) := determinantScalar hn (realized_symbols h)

theorem realized_levi (hn : DeterminantNorm hr W) (h : NormRealization hr W)
    (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    ∃ (S : Relative.Symbol (weight (realizedScalar hn h) i) (c₀ x))
      (φ : S.Index → Model d₀ × ℂ → ℝ),
      (letI := S.finite
       Hyperbolic S.curvature φ ∧ ∀ j z, 0 ≤ S.cover.weight j j (c₀ x, z)) ∧
      ∀ u v, (realizedScalar hn h).levi i x u v = traceIntegral S φ u v := by
  have ha : PairingRealization (weight (realizedScalar hn h) i) (c₀ x) := by
    rw [realizedScalar,scalar_weight]
    exact h i x hx
  obtain ⟨S,φ,hs,hq⟩ := realized_symbol ha
  exact ⟨S,φ,⟨hs,hq⟩,levi_trace S hx hs⟩

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
