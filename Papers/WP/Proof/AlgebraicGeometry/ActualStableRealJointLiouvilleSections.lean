import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleOverlap

/-! Analytic nonvanishing sections and developing charts give the local height formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative


open ComplexEtale


variable {d : ℕ}
local notation "B" => (Model d × ℂ)
local notation "K" => prodJ (Hermitian.J d)
variable {p : Model d × ℂ} {F : Model d × ℂ → Model d × ℂ}
    {f g : Model d × ℂ → ℝ} {c : Model d × ℂ → ℂ}

def FrameMetric (φ f : B → ℝ) (p : B) : Prop :=
  ∃ c : B → ℂ, AnalyticAt ℂ c p ∧
    ∀ᶠ y in 𝓝 p, Real.exp (f y) = Real.exp (-φ y) * Complex.normSq (c y)

theorem gauge_of_section (h : FrameMetric f g p) : Gauge K (-f) g id p := by
  obtain ⟨c,hc,he⟩ := h
  have hn : ∀ᶠ y in 𝓝 p, c y ≠ 0 := by
    filter_upwards [he] with y hy hno
    rw [hno,map_zero,mul_zero] at hy
    exact (Real.exp_pos _).ne' hy
  apply gauge_of_unit hc hn.self_of_nhds
  filter_upwards [he,hn] with y hy ht
  have h := congrArg Real.log hy
  rw [Real.log_exp,Real.log_mul (Real.exp_pos _).ne' (Complex.normSq_pos.mpr ht).ne',
    Real.log_exp] at h
  exact h.symm

variable {ι : Type} [Fintype ι] {x : Model d}
    {C : Relative.Cover ι (Hermitian.J d) x} {φ : ι → Model d × ℂ → ℝ}
    {a : ι → Model d × ℂ → ℂ} {σ τ : Relative.Field C}

theorem metric_sections
    (h : ∀ i z, (x, z) ∈ tsupport (C.weight i i) →
      FrameMetric (φ i) (σ.val i) (x, z) ∨ FrameMetric (φ i) (τ.val i) (x, z)) :
    SectionPair φ σ τ :=
  fun i z hz => (h i z hz).imp gauge_of_section gauge_of_section

variable (hs : ∀ i, ContDiff ℝ ∞ (φ i))
    (h : ∀ i z, locus C i z → Charts (φ i) (a i) (x, z))
    (he : ∀ i j z, z ∈ (C.change i j).coord.source →
      Overlap (C.change i j).F (a i) (a j) (x, z))
    (hp : ∀ i z, (x, z) ∈ tsupport (C.weight i i) →
      FrameMetric (φ i) (σ.val i) (x, z) ∨ FrameMetric (φ i) (τ.val i) (x, z))

def pairingWeight (σ τ : Relative.Field C) : Model d → ℝ :=
  localHeight complex_square hs (transition_of_charts h he) σ τ

include hp in
theorem pairing_levi (u v : Model d) :
    2 * π ^ 2 * hessian (Hermitian.J d) (pairingWeight hs h he σ τ) u v x =
      integrated C φ u v :=
  canonical_levi complex_square hs (transition_of_charts h he)
    (fun i z hz => metric_of_chart (h i z hz)) (metric_sections hp) u v

include hp in
theorem pairing_positive (hw : ∀ i z, 0 ≤ C.weight i i (x, z)) (u : Model d)
    (hd : ∃ i z, 0 < C.weight i i (x, z) ∧ tangent (Hermitian.J d) (φ i) u (x, z) ≠ 0) :
    0 < hessian (Hermitian.J d) (pairingWeight hs h he σ τ) u (Hermitian.J d u) x :=
  canonical_positive complex_square hs (transition_of_charts h he)
    (fun i z hz => metric_of_chart (h i z hz)) (metric_sections hp) hw u hd

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
