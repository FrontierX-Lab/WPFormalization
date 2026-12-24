import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.GraphKernel

/-! A short proved graph-fibre consequence needed for actual point erasure.
It transports arbitrary a.e. predicates to a measurable image of a genuine
standard-Borel probability law. No measurability of the graph-isomorphism
predicate, or measurable choice of its witnesses, is assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.AreaPointAugmentation
open MeasureTheory ProbabilityTheory Set Filter WholePrefixCoupling

variable {A X : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace X] [MeasurableEq X]

theorem ae_image_of_ae_comp (μ : Measure A) [IsProbabilityMeasure μ]
    (f : A → X) (hf : Measurable f) (P : X → Prop)
    (hp : ∀ᵐ a ∂μ, P (f a)) : ∀ᵐ x ∂μ.map f, P x := by
  have hi : ∀ᵐ x ∂μ.map f, ∀ᵐ a ∂graphKernel μ f x, P (f a) := by
    apply Measure.ae_ae_of_ae_bind (graphKernel μ f).aemeasurable
    change ∀ᵐ a ∂graphKernel μ f ∘ₘ (μ.map f), P (f a)
    rw [graphKernel_comp μ f hf]
    exact hp
  filter_upwards [hi,graphKernel_fibre μ f hf] with x hx hfibre
  obtain ⟨a,ha,he⟩ := (hx.and hfibre).exists
  exact he ▸ ha

end WP.V5.Brownian.BC.AreaPointAugmentation
