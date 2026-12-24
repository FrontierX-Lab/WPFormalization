import Papers.WP.Proof.Local.CosetUnfolding.Domain

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Pointwise ENNReal
namespace WP.V5.Local.CosetUnfolding
universe u v
variable {G : Type u} [Group G] (H : Subgroup G)
  {α : Type v} [MulAction G α] [MeasurableSpace α]
  [Countable G] [MeasurableConstSMul G α] {μ : Measure α}
  [SMulInvariantMeasure G α μ] {s : Set α}

local instance instCountableQuotientSubgroup_wPFormalization_1 : Countable (G ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable

/-- Coset unfolding uses the fixed original measure, with no index factor
and with no finite-area, boundedness or integrability assumption. -/
theorem lintegral_inducedDomain (hs : IsFundamentalDomain G s μ) (F : α → ℝ≥0∞) :
    ∫⁻ x in inducedDomain H s, F x ∂μ =
      ∑' q : G ⧸ H, ∫⁻ x in s, F (q.out⁻¹ • x) ∂μ := by
  change (∫⁻ x in ⋃ q : G ⧸ H, q.out⁻¹ • s, F x ∂μ) = _
  rw [lintegral_iUnion₀ (s := fun q : G ⧸ H => q.out⁻¹ • s)
    (fun q => hs.nullMeasurableSet_smul q.out⁻¹) (inverse_representative_aedisjoint H hs) F]
  apply tsum_congr
  intro q
  exact ((measurePreserving_smul q.out⁻¹ μ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul _) F s).symm

/-- Replace the explicitly induced domain by ANY genuine subgroup fundamental
domain. Invariance is the ordinary descent condition of the integrand. -/
theorem lintegral_coset_unfolding (hs : IsFundamentalDomain G s μ)
    {t : Set α} (ht : IsFundamentalDomain H t μ) (F : α → ℝ≥0∞)
    (hF : ∀ (h : H) x, F (h • x) = F x) :
    (∫⁻ x in t, F x ∂μ) = ∑' q : G ⧸ H, ∫⁻ x in s, F (q.out⁻¹ • x) ∂μ := by
  let : SMulInvariantMeasure H α μ := ⟨fun a _ hu =>
    SMulInvariantMeasure.measure_preimage_smul (a : G) hu⟩
  exact (ht.setLIntegral_eq (inducedDomain_isFundamentalDomain H hs) F hF).trans
    (lintegral_inducedDomain H hs F)

/-- Tonelli presents the same identity as the root-frame integral of the
coset sum. Only measurability of this actual integrand is required. -/
theorem lintegral_tsum_coset_unfolding (hs : IsFundamentalDomain G s μ)
    {t : Set α} (ht : IsFundamentalDomain H t μ) (F : α → ℝ≥0∞)
    (hFmeas : Measurable F) (hF : ∀ (h : H) x, F (h • x) = F x) :
    (∫⁻ x in s, ∑' q : G ⧸ H, F (q.out⁻¹ • x) ∂μ) = ∫⁻ x in t, F x ∂μ := by
  rw [lintegral_tsum (μ := μ.restrict s)
    (f := fun (q : G ⧸ H) (x : α) => F (q.out⁻¹ • x))
    (fun q => (hFmeas.comp (measurable_const_smul q.out⁻¹)).aemeasurable)]
  exact (lintegral_coset_unfolding H hs ht F hF).symm

end WP.V5.Local.CosetUnfolding
