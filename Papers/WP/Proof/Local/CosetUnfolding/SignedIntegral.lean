import Papers.WP.Proof.Local.CosetUnfolding.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Signed coset unfolding on the original invariant measure. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Local.CosetUnfolding

open Set MeasureTheory
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] (H : Subgroup G)
  {α : Type*} [MulAction G α] [MeasurableSpace α] [Countable G]
  [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ] {s t : Set α}

/-- Signed coset unfolding follows from the nonnegative equality applied to
the absolute value. The exact domain and measure remain the same. -/
theorem integral_tsum_coset_unfolding (hs : IsFundamentalDomain G s μ)
    (ht : IsFundamentalDomain H t μ) (F : α → ℝ) (hMeas : Measurable F)
    (hInv : ∀ (h : H) x, F (h • x) = F x) (hInt : IntegrableOn F t μ) :
    IntegrableOn (fun x => ∑' q : G ⧸ H, F (q.out⁻¹ • x)) s μ ∧
      (∫ x in s, ∑' q : G ⧸ H, F (q.out⁻¹ • x) ∂μ) = ∫ x in t, F x ∂μ := by
  let : Countable (G ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  let : SMulInvariantMeasure H α μ := ⟨fun a _ hu =>
    SMulInvariantMeasure.measure_preimage_smul (a : G) hu⟩
  have hf (q : G ⧸ H) : AEStronglyMeasurable (fun x => F (q.out⁻¹ • x)) (μ.restrict s) :=
    (hMeas.comp (measurable_const_smul q.out⁻¹)).aestronglyMeasurable
  have hNorm : (∑' q : G ⧸ H, ∫⁻ x in s, ‖F (q.out⁻¹ • x)‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_coset_unfolding H hs ht (fun x => ‖F x‖ₑ)
      (fun h x => congrArg enorm (hInv h x))]
    exact hInt.2.ne
  have hD := inducedDomain_isFundamentalDomain H hs
  have hInd : IntegrableOn F (inducedDomain H s) μ := (ht.integrableOn_iff hD hInv).mp hInt
  refine ⟨⟨AEStronglyMeasurable.tsum hf, ?_⟩, ?_⟩
  · apply lt_of_le_of_lt (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm))
    rw [lintegral_tsum (fun q => (hf q).enorm)]
    exact hNorm.lt_top
  rw [integral_tsum hf hNorm, ht.setIntegral_eq hD hInv]
  change _ = ∫ x in ⋃ q : G ⧸ H, q.out⁻¹ • s, F x ∂μ
  rw [integral_iUnion_ae
    (fun q : G ⧸ H => hs.nullMeasurableSet_smul q.out⁻¹)
    (inverse_representative_aedisjoint H hs) hInd]
  exact tsum_congr fun q =>
    ((measurePreserving_smul q.out⁻¹ μ).setIntegral_image_emb
      (measurableEmbedding_const_smul _) F s).symm

end WP.V5.Local.CosetUnfolding
