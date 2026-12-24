import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCutDescription

/-! Unfolding a labelled orbit on the actual marked quotient and integrating its twist fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

namespace Fixed

variable {S : Fixed} {E : Type} [MeasurableSpace E]

/-- A length chart on the original marked space with the prescribed
subgroup action in every fibre. No quotient volume formula is a field. -/
structure Cut (S : Fixed) (μ₀ : Measure E) (D : E → Description) where
  H : Subgroup S.G
  read : S.X → E
  measurable : Measurable read
  invariant : ∀ (a : H) y, read (a • y) = read y
  C : Type
  [meas : MeasurableSpace C]
  ρ : Measure C
  [finite : SFinite ρ]
  p : E × C → S.X
  chart : MeasurePreserving p (μ₀.prod ρ) S.μ
  right : ∀ᵐ t ∂μ₀, ∀ᵐ c ∂ρ, read (p (t, c)) = t
  fibre : ∀ᵐ t ∂μ₀, Fibre H (D t) (ρ.map (fun c => p (t, c)))

attribute [instance] Cut.meas Cut.finite

variable {μ₀ : Measure E} {D : E → Description}

def Cut.series (A : Cut S μ₀ D) (q : E → ℝ≥0∞) (y : S.X) : ℝ≥0∞ :=
  ∑' c : S.G ⧸ A.H, q (A.read (c.out⁻¹ • y))

theorem Cut.transport (A : Cut S μ₀ D) (q : E → ℝ≥0∞) (hq : Measurable q)
    (w : S.X → ℝ≥0∞) (hw : Measurable w) (hs : ∀ y, (∑' a : A.H, w (a • y)) = 1) :
    AEMeasurable (fun t => q t * (D t).content) μ₀ ∧
    (∫⁻ y, q (A.read y) * w y ∂S.μ) = ∫⁻ t, q t * (D t).content ∂μ₀ := by
  let b (y : S.X) := q (A.read y) * w y
  have hb : Measurable b := (hq.comp A.measurable).mul hw
  have hp : Measurable (fun z => b (A.p z)) := hb.comp A.chart.measurable
  have he : (fun t => ∫⁻ c, b (A.p (t, c)) ∂A.ρ) =ᵐ[μ₀] fun t => q t * (D t).content := by
    filter_upwards [A.right, A.fibre] with t ht hv
    have ht' : Measurable (fun c => A.p (t, c)) :=
      A.chart.measurable.comp measurable_prodMk_left
    rw [← hv.lintegral w hw hs, lintegral_map hw ht', ← lintegral_const_mul _
      (show Measurable (fun c => w (A.p (t, c))) from hw.comp ht')]
    refine lintegral_congr_ae ?_
    filter_upwards [ht] with c hc
    simp only [b, hc]
  refine ⟨hp.lintegral_prod_right'.aemeasurable.congr he, ?_⟩
  change (∫⁻ y, b y ∂S.μ) = _
  rw [← A.chart.lintegral_comp hb, lintegral_prod _ hp.aemeasurable]
  exact lintegral_congr_ae he

def Presented (S : Fixed) (μ₀ : Measure E) (D : E → Description) (q : E → ℝ≥0∞)
    (f : S.X → ℝ≥0∞) : Prop :=
  (∃ A : Cut S μ₀ D, f = A.series q) ∨
  (f = 0 ∧ ∀ t, ∃ a ∈ (D t).children, ¬ WP.Stable a.1 a.2.length)

theorem Presented.integral {q : E → ℝ≥0∞} {f : S.X → ℝ≥0∞}
    (h : Presented S μ₀ D q f) (hq : Measurable q)
    (σ : S.Q → S.X) (hσ : Measurable σ) (hr : RightInverse σ S.proj) :
    Measurable (f ∘ σ) ∧ AEMeasurable (fun t => q t * (D t).content) μ₀ ∧
    (∫⁻ y, f (σ y) ∂S.ν) = ∫⁻ t, q t * (D t).content ∂μ₀ := by
  rcases h with ⟨A, rfl⟩ | ⟨rfl, h⟩
  · let _ : Countable (S.G ⧸ A.H) := (QuotientGroup.mk_surjective (s := A.H)).countable
    obtain ⟨w, hw, hs, hi⟩ := measuredOrbitCharts_exists_subgroup_weight
      S.μ S.ν S.proj σ S.measurable_proj hσ hr S.orbit S.preserving S.measured A.H
    obtain ⟨hm, he⟩ := A.transport q hq w hw hs
    refine ⟨Measurable.tsum fun c : S.G ⧸ A.H =>
      hq.comp (A.measurable.comp ((S.preserving _).measurable.comp hσ)), hm, ?_⟩
    exact (hi (q ∘ A.read) (hq.comp A.measurable) (fun k x =>
      congrArg q (A.invariant k x))).trans he
  · have hz (t : E) := (D t).content_of_unstable (h t)
    simp only [hz, mul_zero, Pi.zero_apply, lintegral_zero]
    exact ⟨measurable_const, aemeasurable_const, trivial⟩

end Fixed

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
