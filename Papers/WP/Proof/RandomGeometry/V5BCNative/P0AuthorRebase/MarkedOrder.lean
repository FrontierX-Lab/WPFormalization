import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.MarkedSplit

/-! The two Fubini reorderings for a marked branch. -/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

variable {Y F G V : Type} [MeasurableSpace Y] [MeasurableSpace F]
  [MeasurableSpace G] [MeasurableSpace V]
  (μ : Measure Y) (ν : Measure F) (ρ : Measure G) (σ : Measure V)
  [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ]

theorem marked_order_right (P : Y → F → G → V → ℝ≥0∞)
    (hp : Measurable (fun p : Y × F × G × V => P p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∫⁻ y, ∫⁻ f, ∫⁻ g, ∫⁻ v, P y f g v ∂σ ∂ρ ∂ν ∂μ) =
      ∫⁻ f, ∫⁻ y, ∫⁻ g, ∫⁻ v, P y f g v ∂σ ∂ρ ∂μ ∂ν := by
  apply lintegral_lintegral_swap
  apply Measurable.aemeasurable
  apply Measurable.lintegral_prod_right
  apply Measurable.lintegral_prod_right
  exact hp.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk
    (measurable_fst.snd.prodMk measurable_snd)))

theorem marked_order_left (P : Y → F → G → V → ℝ≥0∞)
    (hp : Measurable (fun p : Y × F × G × V => P p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∫⁻ y, ∫⁻ f, ∫⁻ g, ∫⁻ v, P y f g v ∂σ ∂ρ ∂ν ∂μ) =
      ∫⁻ f, ∫⁻ v, ∫⁻ y, ∫⁻ g, P y f g v ∂ρ ∂μ ∂σ ∂ν := by
  refine (marked_order_right μ ν ρ σ P hp).trans ?_
  apply lintegral_congr
  intro f
  refine Eq.trans (b := ∫⁻ y, ∫⁻ v, ∫⁻ g, P y f g v ∂ρ ∂σ ∂μ) ?_ ?_
  · apply lintegral_congr
    intro y
    apply lintegral_lintegral_swap
    exact (hp.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).aemeasurable
  · apply lintegral_lintegral_swap
    apply Measurable.aemeasurable
    apply Measurable.lintegral_prod_right
    exact hp.comp (measurable_fst.fst.prodMk
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst.snd)))

end WP.V5.Brownian.BC.P0AuthorRebase
