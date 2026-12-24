import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.Finset.Sort
import Papers.WP.Proof.Local.FiniteFactorial.MeasurableImages
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
import Papers.WP.Proof.Local.V5FiniteFactorialDefinitions
import Papers.WP.Proof.Local.TupleIntegral.PolishAndCap

/-! Finite simple PSL₂ configurations with the original counting-evaluation
sigma-algebra are standard Borel. The proof uses finite, strictly ordered
codes in a countable product, with a fixed padding value. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.WindowProbability.Classical
open MeasureTheory MeasurableSpace Set WP.V5.Local WP.V5.Local.Factorial
open scoped ENNReal
set_option maxHeartbeats 1000000 in
theorem actualConfiguration_standardBorel : StandardBorelSpace (Configuration PSL2) := by
  classical
  let _ : StandardBorelSpace PSL2 := WP.V5.Local.TupleIntegral.psl_standardBorel
  let encode := embeddingReal PSL2
  have hEncode : MeasurableEmbedding encode := measurableEmbedding_embeddingReal PSL2
  let _ : LinearOrder PSL2 := LinearOrder.lift' encode hEncode.injective
  let Mark (c : Option ℚ) : Set ℝ := c.elim univ (fun v => Iic (v : ℝ))
  have hMark (c : Option ℚ) : MeasurableSet (Mark c) := by
    cases c with
    | none => exact MeasurableSet.univ
    | some q => exact measurableSet_Iic
  have hCountMeasure : Measurable (Configuration.countingMeasure : Configuration PSL2 → Measure PSL2) :=
    measurable_iff_comap_le.mpr le_rfl
  let signal (q : Configuration PSL2) (c : Option ℚ) :=
    q.countingMeasure (encode ⁻¹' Mark c)
  have hSignal : Measurable signal := Measurable.of_eval (fun c =>
    (Measure.measurable_coe (hEncode.measurable (hMark c))).comp hCountMeasure)
  let _ : MeasurableSingletonClass PSL2 := inferInstance
  have hSingle (q : Configuration PSL2) (a : PSL2) :
      q.countingMeasure {a} = if a ∈ q.atoms then 1 else 0 := by
    rw [Configuration.countingMeasure, Measure.finsetSum_apply]
    simp [Measure.dirac_apply', Set.indicator_apply]
  have hCountInj : Function.Injective
      (Configuration.countingMeasure : Configuration PSL2 → Measure PSL2) := by
    intro p q h
    have hAtoms : p.atoms = q.atoms := by
      ext a
      have ha := congrArg (fun (m : Measure PSL2) => m ({a} : Set PSL2)) h
      by_cases hp : a ∈ p.atoms <;> by_cases hq : a ∈ q.atoms <;>
        simp [hSingle,hp,hq] at ha ⊢
    cases p
    cases q
    congr
  have hSignalInj : Function.Injective signal := by
    intro p q h
    apply hCountInj
    apply hEncode.map_injective
    let I := range (fun a : ℚ => Iic (a : ℝ))
    have hGen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom I := by
      rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iic_rat,
        iUnion_singleton_eq_range]
    have hPi : IsPiSystem I := by
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
      rcases le_total (a : ℝ) b with h | h
      · exact ⟨a, (inter_eq_left.mpr (Iic_subset_Iic.mpr h)).symm⟩
      · exact ⟨b, (inter_eq_right.mpr (Iic_subset_Iic.mpr h)).symm⟩
    let _ : IsFiniteMeasure p.countingMeasure := by
      unfold Configuration.countingMeasure
      infer_instance
    apply ext_of_generate_finite I hGen hPi
    · rintro _ ⟨b,rfl⟩
      rw [Measure.map_apply hEncode.measurable measurableSet_Iic,
        Measure.map_apply hEncode.measurable measurableSet_Iic]
      exact congrFun h (some b)
    · rw [Measure.map_apply hEncode.measurable MeasurableSet.univ,
        Measure.map_apply hEncode.measurable MeasurableSet.univ]
      exact congrFun h none
  obtain ⟨D,hDc,hDm,hDsep⟩ := exists_countable_separating
    (Option ℚ → ℝ≥0∞) MeasurableSet univ
  let _ : CountablySeparated (Configuration PSL2) := by
    refine ⟨⟨preimage signal '' D,hDc.image _,?_,?_⟩⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact hSignal (hDm s hs)
    · intro p _ q _ h
      apply hSignalInj
      exact hDsep (signal p) (mem_univ _) (signal q) (mem_univ _)
        (fun s hs => h (signal ⁻¹' s) ⟨s,hs,rfl⟩)
  let Layer (n : ℕ) : Set (ℕ × (ℕ → PSL2)) :=
    {p | p.1 = n ∧ StrictMono (fun i : Fin n => p.2 i.val) ∧
      ∀ j : ℕ, n ≤ j → p.2 j = 1}
  let carrier := ⋃ n, Layer n
  let Codes := ↥carrier
  have hLayer (n : ℕ) : MeasurableSet (Layer n) := by
    have hMono : MeasurableSet {p : ℕ × (ℕ → PSL2) |
        StrictMono (fun i : Fin n => p.2 i.val)} := by
      have hEq : {p : ℕ × (ℕ → PSL2) | StrictMono (fun i : Fin n => p.2 i.val)} =
          ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {p | encode (p.2 i.val) < encode (p.2 j.val)} := by
        ext p
        simp only [mem_ofPred_eq,mem_iInter,StrictMono]
        rfl
      rw [hEq]
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
        MeasurableSet.iInter (fun _ => measurableSet_lt
          (hEncode.measurable.comp ((measurable_pi_apply i.val).comp measurable_snd))
          (hEncode.measurable.comp ((measurable_pi_apply j.val).comp measurable_snd)))))
    have hPad : MeasurableSet {p : ℕ × (ℕ → PSL2) | ∀ j : ℕ, n ≤ j → p.2 j = 1} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
        ((measurable_pi_apply j).comp measurable_snd) (measurableSet_singleton 1)))
    exact (measurable_fst (measurableSet_singleton n)).inter (hMono.inter hPad)
  let _ : PolishSpace PSL2 := WP.V5.Local.TupleIntegral.psl_polish
  let _ : StandardBorelSpace (ℕ × (ℕ → PSL2)) := ⟨inferInstance,inferInstance,inferInstance⟩
  let _ : StandardBorelSpace Codes := (MeasurableSet.iUnion hLayer).standardBorel
  let digits (p : Codes) (i : Fin p.val.1) := p.val.2 i.val
  have hdigit (p : Codes) : StrictMono (digits p) := by
    obtain ⟨n,hn,hm,_⟩ := mem_iUnion.mp p.property
    exact hn ▸ hm
  have hPad (p : Codes) : ∀ j : ℕ, p.val.1 ≤ j → p.val.2 j = 1 := by
    obtain ⟨n,hn,_,hp⟩ := mem_iUnion.mp p.property
    exact hn ▸ hp
  let F : Codes → Configuration PSL2 := fun p => ⟨Finset.univ.image (digits p)⟩
  have hCard (p : Codes) : (F p).atoms.card = p.val.1 := by
    simp [F,Finset.card_image_of_injective _ (hdigit p).injective]
  have hInj : Function.Injective F := by
    intro p q h
    have hn : p.val.1 = q.val.1 := (hCard p).symm.trans
      ((congrArg (fun c : Configuration PSL2 => c.atoms.card) h).trans (hCard q))
    apply Subtype.ext
    refine Prod.ext hn (funext fun i => ?_)
    by_cases hi : i < p.val.1
    · let s := (F p).atoms
      have hs : s.card = p.val.1 := hCard p
      have hf (j : Fin p.val.1) : p.val.2 j.val ∈ s :=
        Finset.mem_image_of_mem (digits p) (Finset.mem_univ j)
      have hg (j : Fin p.val.1) : q.val.2 j.val ∈ s := by
        change q.val.2 j.val ∈ (F p).atoms
        rw [h]
        exact Finset.mem_image_of_mem (digits q) (Finset.mem_univ
          (⟨j.val,hn ▸ j.isLt⟩ : Fin q.val.1))
      have hm : StrictMono (fun j : Fin p.val.1 => q.val.2 j.val) := by
        rw [hn]
        exact hdigit q
      have hSeq := (Finset.orderEmbOfFin_unique hs hf (hdigit p)).trans
        (Finset.orderEmbOfFin_unique hs hg hm).symm
      exact congrFun hSeq ⟨i,hi⟩
    · have hpi := hPad p i (le_of_not_gt hi)
      have hqi := hPad q i (hn ▸ le_of_not_gt hi)
      rw [hpi,hqi]
  have hSurj : Function.Surjective F := by
    intro q
    let n := q.atoms.card
    let emb := q.atoms.orderEmbOfFin (rfl : q.atoms.card = n)
    let extend (i : ℕ) : PSL2 := if hi : i < n then emb ⟨i,hi⟩ else 1
    let p : Codes := ⟨(n,extend), mem_iUnion.mpr ⟨n, rfl,
      (show StrictMono (fun i : Fin n => extend i.val) by
        simpa [extend, Fin.isLt] using emb.strictMono),
      (fun i hi => dite_eq_right (not_lt_of_ge hi))⟩⟩
    refine ⟨p,?_⟩
    have hAtom : (F p).atoms = q.atoms := by
      ext a
      change a ∈ Finset.univ.image (digits p) ↔ a ∈ q.atoms
      have he : digits p = emb := by
        funext i
        exact dite_eq_left i.isLt
      rw [he]
      have hR : Set.range emb = (q.atoms : Set PSL2) := q.atoms.range_orderEmbOfFin rfl
      rw [Finset.mem_image]
      simpa only [Finset.mem_univ, true_and, ← mem_range, Finset.mem_coe] using Set.ext_iff.mp hR a
    calc
      F p = Configuration.mk (F p).atoms := by cases F p; rfl
      _ = Configuration.mk q.atoms := congrArg Configuration.mk hAtom
      _ = q := by cases q; rfl
  have hMeas : Measurable F := by
    let branch (n : ℕ) (p : Codes) : Configuration PSL2 :=
      ⟨Finset.univ.image (fun i : Fin n => p.val.2 i.val)⟩
    have hBranch (n : ℕ) : Measurable (branch n) :=
      (InversionProof.measurable_image_configuration (Finset.univ : Finset (Fin n))).comp
        (Measurable.of_eval (fun i => (measurable_pi_apply i.val).comp
          (measurable_snd.comp measurable_subtype_coe)))
    intro U hU
    have he : F ⁻¹' U = ⋃ n : ℕ, {p : Codes | p.val.1 = n} ∩ ((branch n) ⁻¹' U) := by
      ext p
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨p.val.1,rfl,h⟩, by rintro ⟨n,hn,h⟩; subst n; exact h⟩
    rw [he]
    exact MeasurableSet.iUnion (fun n =>
      ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton n)).inter (hBranch n hU))
  let b := Equiv.ofBijective F ⟨hInj,hSurj⟩
  have hEmbed := hMeas.measurableEmbedding hInj
  let e : Codes ≃ᵐ Configuration PSL2 :=
    ⟨b,hMeas,fun A hA => by
      have hEq : b.symm ⁻¹' A = F '' A := by
        ext q
        constructor
        · intro hq
          exact ⟨b.symm q,hq,b.apply_symm_apply q⟩
        · rintro ⟨p,hp,rfl⟩
          change b.symm (b p) ∈ A
          rw [b.symm_apply_apply]
          exact hp
      rw [hEq]
      exact hEmbed.measurableSet_image.mpr hA⟩
  let upgraded := upgradeStandardBorel Codes
  let _ : TopologicalSpace Codes := upgraded.toTopologicalSpace
  let _ : BorelSpace Codes := upgraded.toBorelSpace
  let _ : PolishSpace Codes := upgraded.toPolishSpace
  let t : TopologicalSpace (Configuration PSL2) := TopologicalSpace.induced e.symm inferInstance
  let _ : BorelSpace (Configuration PSL2) := e.symm.measurableEmbedding.borelSpace ⟨rfl⟩
  let _ : PolishSpace (Configuration PSL2) := e.symm.toEquiv.polishSpace_induced
  exact ⟨t,inferInstance,inferInstance⟩
end WP.V5.Local.WindowProbability.Classical
