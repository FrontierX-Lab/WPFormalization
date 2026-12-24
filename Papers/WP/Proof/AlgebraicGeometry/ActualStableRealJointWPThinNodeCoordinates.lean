import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeIsolated

/-! Node coordinates separate the central point and miss both axes on the smooth fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

theorem node_coordinates [IsAffine S] [IsLocallyNoetherian S] [IsAffine W]
    (r : W ⟶ F.prestable.curve) [IsOpenImmersion r]
    (x : Point W) (hn : r (x o) ∉ (p).smoothLocus) :
    ∃ X Y : Point W → ℂ, X x = 0 ∧ Y x = 0 ∧
      ∀ᶠ y in around x, Tendsto X (around y) (𝓝 (X y)) ∧ Tendsto Y (around y) (𝓝 (Y y)) ∧
        (∀ (a : ℂ → Point W) (z : ℂ), a z = y → AnalyticPoints a z →
          AnalyticAt ℂ (X ∘ a) z ∧ AnalyticAt ℂ (Y ∘ a) z) ∧
        (Smooth (pullback.snd p (y ≫ r ≫ p)) → X y ≠ 0 ∧ Y y ≠ 0) ∧
        (y ≫ r ≫ p = x ≫ r ≫ p → X y = 0 → Y y = 0 → y = x) := by
  obtain ⟨B,t,q,hq,rfl,hc⟩ := node_chart F r x hn
  obtain ⟨C⟩ := hc
  have ht : (q ≫ r) (t o) ∉ (p).smoothLocus := hn
  have hx : pull (t ≫ C.n) (first C.smoothing) = 0 := branch_zero F C t ht false
  have hy : pull (t ≫ C.n) (second C.smoothing) = 0 := branch_zero F C t ht true
  obtain ⟨b,hb,hb',_⟩ := affine_branch q t
  obtain ⟨d,hd,he⟩ := nonsplit F C t hx hy
  have h := (here hb').2.1
  rw [hb] at h
  have hl := value_tendsto (h.comp (C.n ≫ relativeAffineNodeProjection C.smoothing)) d
  have hh := (tendsto_around.mpr h).eventually (isolated_origin F C t hx hy)
  refine ⟨fun y => pull (b y ≫ C.n) (first C.smoothing),
    fun y => pull (b y ≫ C.n) (second C.smoothing),by simp only [hb,hx],
    by simp only [hb,hy],?_⟩
  filter_upwards [hb',hh,hl.eventually_ne hd] with y hb₁ hb₂ hb₃
  refine ⟨value_tendsto (hb₁.2.1.comp C.n) _,value_tendsto (hb₁.2.1.comp C.n) _,?_,?_,?_⟩
  · intro a z hz ha
    have h' := (hb₁.2.2 a z hz ha).comp C.n
    exact ⟨value_analytic h' _,value_analytic h' _⟩
  · intro hs
    apply he (b y) hb₃
    rw [Category.assoc q,← Category.assoc (b y),hb₁.1]
    exact hs
  intro h₀ h₁ h₂
  have hh' : b y = t := by
    refine hb₂ ?_ h₁ h₂
    simpa only [Category.assoc] using
      (show (b y ≫ q) ≫ r ≫ p = (t ≫ q) ≫ r ≫ p by rw [hb₁.1,h₀])
  rw [← hb₁.1,hh']

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
