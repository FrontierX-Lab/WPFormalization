import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.Lift

/-! The common-window coupling is measurable in the original lifetimes.
The complete paths retain both conditional marginals and the entire original
latent sample, including the actual pair of lifetimes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- Couple full labels measurably over the original source. On a source
event where the conditional window laws match, the two windows agree
with probability exactly the probability of that source event. -/
theorem couple_label_kernels_over_source
    {Ω U W : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq Ω]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace W] [MeasurableEq W]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (κ η : Kernel Ω U) [IsMarkovKernel κ] [IsMarkovKernel η]
    (f g : U → W) (hf : Measurable f) (hg : Measurable g)
    (F : Set Ω) (hF : MeasurableSet F)
    (hLaw : ∀ ω ∈ F, (κ ω).map f = (η ω).map g) :
    ∃ Q : Measure ((Ω × U) × (Ω × U)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = P ⊗ₘ κ ∧ Q.map Prod.snd = P ⊗ₘ η ∧
      (∀ᵐ q ∂ Q, q.1.1 = q.2.1) ∧
      Q {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F ∧ f q.1.2 = g q.2.2} = P F := by
  classical
  let D (s : W) := (s,s)
  have hD : Measurable D := measurable_id.prodMk measurable_id
  let _ : IsMarkovKernel (κ.map f) := Kernel.IsMarkovKernel.map κ hf
  let _ : IsMarkovKernel (η.map g) := Kernel.IsMarkovKernel.map η hg
  let L := (κ.map f).map D
  let N := (κ.map f) ×ₖ (η.map g)
  let K := Kernel.piecewise hF L N
  let _ : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hD
  let _ : IsMarkovKernel N := inferInstance
  let _ : IsMarkovKernel K := inferInstance
  have hL₁ : L.fst = κ.map f := by
    ext ω S hS
    rw [Kernel.fst_apply' _ _ hS]
    exact Kernel.map_apply' _ hD _ (measurable_fst hS)
  have hL₂ : L.snd = κ.map f := by
    ext ω S hS
    rw [Kernel.snd_apply' _ _ hS]
    exact Kernel.map_apply' _ hD _ (measurable_snd hS)
  have hK₁ : K.fst = κ.map f := by
    ext ω S hS
    rw [Kernel.fst_apply' _ _ hS,Kernel.piecewise_apply]
    by_cases h : ω ∈ F
    · rw [ite_eq_left h,← Kernel.fst_apply' _ _ hS,hL₁]
    · rw [ite_eq_right h,← Kernel.fst_apply' _ _ hS,Kernel.fst_prod]
  have hK₂ : K.snd = η.map g := by
    ext ω S hS
    rw [Kernel.snd_apply' _ _ hS,Kernel.piecewise_apply]
    by_cases h : ω ∈ F
    · rw [ite_eq_left h,← Kernel.snd_apply' _ _ hS,hL₂,Kernel.map_apply _ hf,
        Kernel.map_apply _ hg,hLaw ω h]
    · rw [ite_eq_right h,← Kernel.snd_apply' _ _ hS,Kernel.snd_prod]
  let φ := Prod.map (id : Ω → Ω) f
  let ψ := Prod.map (id : Ω → Ω) g
  have hφ : Measurable φ := measurable_id.prodMap hf
  have hψ : Measurable ψ := measurable_id.prodMap hg
  let assemble (v : Ω × (W × W)) := ((v.1,v.2.1),(v.1,v.2.2))
  have hAssemble : Measurable assemble :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk (measurable_fst.prodMk measurable_snd.snd)
  let R := (P ⊗ₘ K).map assemble
  let _ : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hAssemble.aemeasurable).mpr inferInstance
  have hR₁ : R.map Prod.fst = (P ⊗ₘ κ).map φ := by
    change ((P ⊗ₘ K).map assemble).map Prod.fst = _
    rw [Measure.map_map measurable_fst hAssemble]
    change (P ⊗ₘ K).map (Prod.map id Prod.fst) = _
    rw [← Measure.compProd_map measurable_fst,← Kernel.fst_eq,hK₁,Measure.compProd_map hf]
  have hR₂ : R.map Prod.snd = (P ⊗ₘ η).map ψ := by
    change ((P ⊗ₘ K).map assemble).map Prod.snd = _
    rw [Measure.map_map measurable_snd hAssemble]
    change (P ⊗ₘ K).map (Prod.map id Prod.snd) = _
    rw [← Measure.compProd_map measurable_snd,← Kernel.snd_eq,hK₂,Measure.compProd_map hg]
  let _ : MeasurableEq (Ω × W) := ⟨by
    have h := (measurableSet_eq_fun (measurable_fst.fst : Measurable (fun p : (Ω × W) × (Ω × W) => p.1.1))
      measurable_snd.fst).inter (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd)
    simpa only [Set.diagonal,Prod.ext_iff,Set.ofPred_and] using h⟩
  obtain ⟨Q,hQ,hQ₁,hQ₂,hPair⟩ := BC.WholePrefixCoupling.exists_whole_lift
    (P ⊗ₘ κ) (P ⊗ₘ η) φ hφ ψ hψ R hR₁ hR₂
  let read (q : (Ω × U) × (Ω × U)) := (φ q.1,ψ q.2)
  have hRead : Measurable read := (hφ.comp measurable_fst).prodMk (hψ.comp measurable_snd)
  have hSame : MeasurableSet {v : (Ω × W) × (Ω × W) | v.1.1 = v.2.1} :=
    measurableSet_eq_fun measurable_fst.fst measurable_snd.fst
  have hSameR : ∀ᵐ v ∂ R, v.1.1 = v.2.1 :=
    (ae_map_iff hAssemble.aemeasurable hSame).mpr (Filter.Eventually.of_forall fun _ => rfl)
  have hSameQ := ae_of_ae_map hRead.aemeasurable
    (show ∀ᵐ v ∂ Q.map read, v.1.1 = v.2.1 by rw [hPair]; exact hSameR)
  refine ⟨Q,hQ,hQ₁,hQ₂,hSameQ,?_⟩
  let E : Set ((Ω × W) × (Ω × W)) := {v | v.1.1 = v.2.1 ∧ v.1.1 ∈ F ∧ v.1.2 = v.2.2}
  have hE : MeasurableSet E :=
    hSame.inter ((measurable_fst.fst hF).inter (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd))
  change Q (read ⁻¹' E) = P F
  rw [← Measure.map_apply hRead hE,hPair]
  change (P ⊗ₘ K).map assemble E = P F
  rw [Measure.map_apply hAssemble hE,
    Measure.compProd_apply (hAssemble hE)]
  have hSections (ω : Ω) : K ω (Prod.mk ω ⁻¹' (assemble ⁻¹' E)) = F.indicator (fun _ => 1) ω := by
    by_cases hw : ω ∈ F
    · rw [indicator_of_mem hw,Kernel.piecewise_apply,ite_eq_left hw,Kernel.map_apply' _ hD _
        (measurable_prodMk_left (hAssemble hE))]
      have hSet : D ⁻¹' (Prod.mk ω ⁻¹' (assemble ⁻¹' E)) = univ := by
        ext v
        simp [D,assemble,E,hw]
      rw [hSet,measure_univ]
    · rw [indicator_of_notMem hw]
      have hSet : Prod.mk ω ⁻¹' (assemble ⁻¹' E) = ∅ := by
        ext v
        simp [assemble,E,hw]
      rw [hSet,measure_empty]
  rw [funext hSections,lintegral_indicator hF]
  simp

end WP.V5.Brownian.TangentCoding
