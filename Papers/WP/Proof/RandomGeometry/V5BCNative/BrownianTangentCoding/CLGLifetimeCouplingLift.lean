import Papers.WP.Proof.Probability.V5BrownianClassicalStatements
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Lift the coupling of the three lifetime readouts to the original
whole paths, keeping their exact distributions by disintegration. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace WP.V5.Brownian.TangentCoding

open WP.V5.Brownian.Classical

private theorem map_first_of_comap_compProd
    {Δ E A : Type*} [MeasurableSpace Δ] [MeasurableSpace E] [MeasurableSpace A]
    (R : Measure Δ) [SFinite R] (k : Kernel E A) [IsMarkovKernel k]
    (f : Δ → E) (hf : Measurable f) :
    (R ⊗ₘ k.comap f hf).map (Prod.map f id) = (R.map f) ⊗ₘ k := by
  ext W hW
  rw [Measure.map_apply (hf.prodMap measurable_id) hW,
    Measure.compProd_apply ((hf.prodMap measurable_id) hW), Measure.compProd_apply hW,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hW) hf]
  apply lintegral_congr
  intro d
  rw [Kernel.comap_apply]
  rfl

/-- The finite and infinite path marginals survive a maximal coupling
of their actual readouts. The failure probability is exactly the
published total-variation distance of those readout laws. -/
theorem exists_path_coupling_of_projected_totalVariation
    {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace E]
    [Nonempty A] [Nonempty B] [MeasurableEq E]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (f : A → E) (g : B → E) (hf : Measurable f) (hg : Measurable g) :
    ∃ Q : ProbabilityMeasure (A × B),
      Q.toMeasure.map Prod.fst = μ.toMeasure ∧ Q.toMeasure.map Prod.snd = ν.toMeasure ∧
      Q.toMeasure.real {p | f p.1 ≠ g p.2} = totalVariationDistance (μ.map f) (ν.map g) := by
  obtain ⟨R,hRL,hRR,hR⟩ := maximal_coupling (μ.map f) (ν.map g)
  let k := condDistrib id f μ.toMeasure
  let l := condDistrib id g ν.toMeasure
  let k' : Kernel (E×E) A := k.comap (Prod.fst : E × E → E) measurable_fst
  let l' : Kernel (E×E) B := l.comap (Prod.snd : E × E → E) measurable_snd
  let _ : IsMarkovKernel k' := Kernel.IsMarkovKernel.comap _ measurable_fst
  let _ : IsMarkovKernel l' := Kernel.IsMarkovKernel.comap _ measurable_snd
  let K := k' ×ₖ l'
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (k' ×ₖ l'))
  let M := R.toMeasure ⊗ₘ K
  let _ : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (R.toMeasure ⊗ₘ K))
  let L (p : (E × E) × (A × B)) := (p.1.1, p.2.1)
  let U (p : (E × E) × (A × B)) := (p.1.2, p.2.2)
  have hL : Measurable L := measurable_fst.fst.prodMk measurable_snd.fst
  have hU : Measurable U := measurable_fst.snd.prodMk measurable_snd.snd
  have hGraphL : M.map L = μ.toMeasure.map (fun x => (f x,x)) := by
    rw [show L = (Prod.map Prod.fst id) ∘ (Prod.map id Prod.fst) from rfl,
      ← Measure.map_map (measurable_fst.prodMap measurable_id) (measurable_id.prodMap measurable_fst)]
    change ((R.toMeasure ⊗ₘ K).map (Prod.map id Prod.fst)).map (Prod.map Prod.fst id) = _
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq K]
    change (R.toMeasure ⊗ₘ (k' ×ₖ l').fst).map (Prod.map Prod.fst id) = _
    rw [Kernel.fst_prod]
    change (R.toMeasure ⊗ₘ k.comap Prod.fst measurable_fst).map (Prod.map Prod.fst id) = _
    rw [map_first_of_comap_compProd, hRL]
    exact compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable
  have hGraphU : M.map U = ν.toMeasure.map (fun x => (g x,x)) := by
    rw [show U = (Prod.map Prod.snd id) ∘ (Prod.map id Prod.snd) from rfl,
      ← Measure.map_map (measurable_snd.prodMap measurable_id) (measurable_id.prodMap measurable_snd)]
    change ((R.toMeasure ⊗ₘ K).map (Prod.map id Prod.snd)).map (Prod.map Prod.snd id) = _
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq K]
    change (R.toMeasure ⊗ₘ (k' ×ₖ l').snd).map (Prod.map Prod.snd id) = _
    rw [Kernel.snd_prod]
    change (R.toMeasure ⊗ₘ l.comap Prod.snd measurable_snd).map (Prod.map Prod.snd id) = _
    rw [map_first_of_comap_compProd, hRR]
    exact compProd_map_condDistrib hg.aemeasurable measurable_id.aemeasurable
  have hOnL : ∀ᵐ p ∂M, f p.2.1 = p.1.1 := by
    have h : ∀ᵐ p : E × A ∂M.map L, f p.2 = p.1 := by
      rw [hGraphL]
      exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).mpr (ae_of_all _ fun _ => rfl)
    exact ae_of_ae_map hL.aemeasurable h
  have hOnR : ∀ᵐ p ∂M, g p.2.2 = p.1.2 := by
    have h : ∀ᵐ p : E × B ∂M.map U, g p.2 = p.1 := by
      rw [hGraphU]
      exact (ae_map_iff (hg.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst)).mpr (ae_of_all _ fun _ => rfl)
    exact ae_of_ae_map hU.aemeasurable h
  let M' : ProbabilityMeasure ((E×E)×(A×B)) := ⟨M,inferInstance⟩
  refine ⟨ProbabilityMeasure.map M' (Prod.snd : (E×E)×(A×B) → A×B), ?_, ?_, ?_⟩
  · change (M.map Prod.snd).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_snd]
    change M.map (Prod.snd ∘ L) = _
    rw [← Measure.map_map measurable_snd hL,hGraphL]
    have hPair : Measurable (fun x : A => (f x,x)) := hf.prodMk measurable_id
    rw [Measure.map_map measurable_snd hPair]
    exact Measure.map_id
  · change (M.map Prod.snd).map Prod.snd = _
    rw [Measure.map_map measurable_snd measurable_snd]
    change M.map (Prod.snd ∘ U) = _
    rw [← Measure.map_map measurable_snd hU,hGraphU]
    have hPair : Measurable (fun x : B => (g x,x)) := hg.prodMk measurable_id
    rw [Measure.map_map measurable_snd hPair]
    exact Measure.map_id
  · change (M.map Prod.snd).real {p | f p.1 ≠ g p.2} = _
    unfold Measure.real
    have hMismatch : MeasurableSet {p : A×B | f p.1 ≠ g p.2} :=
      (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)).compl
    rw [Measure.map_apply measurable_snd hMismatch]
    have hSet : Prod.snd ⁻¹' {p : A × B | f p.1 ≠ g p.2} =ᵐ[M]
        Prod.fst ⁻¹' {p : E × E | p.1 ≠ p.2} := by
      filter_upwards [hOnL,hOnR] with p h₁ h₂
      change (f p.2.1 ≠ g p.2.2) = (p.1.1 ≠ p.1.2)
      rw [h₁,h₂]
    have hDiff : MeasurableSet {p : E×E | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have hMfst : M.map Prod.fst = R.toMeasure := Measure.fst_compProd _ _
    rw [measure_congr hSet, ← Measure.map_apply measurable_fst hDiff, hMfst]
    exact hR

end WP.V5.Brownian.TangentCoding
