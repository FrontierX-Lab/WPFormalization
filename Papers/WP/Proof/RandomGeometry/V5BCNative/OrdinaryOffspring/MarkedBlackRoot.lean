import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.NativeMoments
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlackPortDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPortIndex.Full
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstRecordExact.Frame
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.CutSum

/-! The first black-root Kesten marking of the original cut-root angular
cells. Removing the incoming black stub leaves the true offspring ports.
Counting the possible mutant children recovers the ordinary size bias. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP.V5.Brownian.BC.Geometry Common VertexRoot CutRootComparison

/-- An actual black descendant port, excluding the original incoming stub. -/
abbrev BlackOffspringPort (p : PatchShape) :=
  {i : BlackPort p // i.val ≠ Sum.inl ()}

instance (p : PatchShape) : Fintype (BlackOffspringPort p) := Fintype.ofFinite _

theorem card_blackOffspringPort (p : PatchShape) (hp : ¬ RootPortRed p) :
    Fintype.card (BlackOffspringPort p) = blackPorts p - 1 := by
  classical
  let a : BlackPort p := ⟨Sum.inl (), hp⟩
  let e : BlackOffspringPort p ≃ {i : BlackPort p // ¬ i = a} :=
    Equiv.subtypeEquivRight (fun i =>
      ⟨fun h e => h (congrArg Subtype.val e), fun h e => h (Subtype.ext e)⟩)
  rw [Fintype.card_congr e, Fintype.card_subtype_compl (fun i : BlackPort p => i = a),
    Fintype.card_subtype_eq]
  rw [blackPorts, Nat.card_eq_fintype_card]

open HeadForest ComponentPruning ComponentPatch

/-- The marked offspring on a cropped black-root cell are precisely the
actual saved downward branches. The incoming slot is excluded by its
original address. -/
def blackOffspringPortEquivCrop (c : CroppedTree) (hc : retainedRedLeaves c ≤ 1) :
    BlackIndex c ≃ BlackOffspringPort (candidatePatch c false) := by
  let e := fullBlackPortEquiv c false hc (by simp)
  let f (j : BlackIndex c) : BlackOffspringPort (candidatePatch c false) :=
    ⟨e (Sum.inr j),by
      change Sum.inr (blackLeafNode c j) ≠ Sum.inl ()
      exact Sum.inr_ne_inl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    exact Sum.inr.inj (e.injective (congrArg Subtype.val h))
  · intro j
    obtain ⟨i,hi⟩ := e.surjective j.val
    cases i with
    | inl i =>
      have he : (e (Sum.inl i)).val = Sum.inl () := rfl
      exact (j.property ((congrArg Subtype.val hi).symm.trans he)).elim
    | inr i =>
      exact ⟨i,Subtype.ext hi⟩

abbrev BlackMutantRootSeed := Σ p : PatchShape, Coordinates p.shape × BlackOffspringPort p

open TerminalStability TerminalPortIndex FirstRecordExact FixedCutProduct

/-- The true black-root marked angular seed of the retained first-cut
parent. Replacing the outgoing subtree by the terminal leaf changes
neither the retained angles nor the address of its selected port. -/
def blackMutantAtFirstCut (q : CutRecord) : BlackMutantRootSeed :=
  let b := parentFrame q.1 q.2
  let c := b.fill .nil
  ⟨candidatePatch c false, candidateAngles c false,
    ⟨survivorPort b false .nil, Sum.inr_ne_inl⟩⟩

/-- The actual selected cut address reads directly from the marked seed. -/
theorem blackMutantAtFirstCut_address (q : CutRecord) :
    let b := parentFrame q.1 q.2
    portAddress (b.fill .nil) false (blackMutantAtFirstCut q).2.2.val =
      some b.address := by
  dsimp only [blackMutantAtFirstCut, survivorPort]
  rw [portAddress_fullBlackPort]
  exact congrArg some (slotIndex_address _ _)

def forgetBlackMutant (d : BlackMutantRootSeed) : RootBlobSeed := ⟨d.1, d.2.1⟩

theorem measurable_forgetBlackMutant : Measurable forgetBlackMutant := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  exact (WP.V5.BC.measurable_sigma_inclusion p).comp measurable_fst

/-- The ordinary cut-root angular weight for each possible marked offspring.
There is no parent stub among the candidates. The red-root cells are excluded. -/
def blackMutantRootMeasure : Measure BlackMutantRootSeed := by
  classical
  exact Measure.sum fun p : PatchShape =>
    if RootPortRed p then 0 else
    patchWeight p • ((patchCellMeasure p).prod Measure.count).map (Sigma.mk p)

/-- On a real black-root cell, the angular law of any specific marked
offspring carries exactly the unmodified ordinary cell weight. -/
theorem blackMutantRootMeasure_cell (p : PatchShape) (hp : ¬ RootPortRed p)
    (i : BlackOffspringPort p) (s : Set (Coordinates p.shape)) (hs : MeasurableSet s) :
    blackMutantRootMeasure (Sigma.mk p '' (s ×ˢ ({i} : Set (BlackOffspringPort p)))) =
      patchWeight p * patchCellMeasure p s := by
  classical
  let E : Set BlackMutantRootSeed := Sigma.mk p '' (s ×ˢ ({i} : Set (BlackOffspringPort p)))
  have hinj : Function.Injective
      (fun x : Coordinates p.shape × BlackOffspringPort p => (⟨p,x⟩ : BlackMutantRootSeed)) := by
    intro x y h
    exact eq_of_heq (Sigma.mk.inj h).2
  have he : (Sigma.mk p) ⁻¹' E = s ×ˢ ({i} : Set (BlackOffspringPort p)) :=
    Set.preimage_image_eq _ hinj
  have hOther (q : PatchShape) (hq : q ≠ p) :
      (Sigma.mk q) ⁻¹' E = ∅ := by
    ext w
    simp only [mem_preimage, mem_empty_iff_false, iff_false, E]
    rintro ⟨z, _, hz⟩
    exact hq (congrArg Sigma.fst hz).symm
  have hE : MeasurableSet E := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro q
    change MeasurableSet ((Sigma.mk q) ⁻¹' E)
    by_cases hq : q = p
    · subst q
      rw [he]
      exact hs.prod (measurableSet_singleton i)
    · rw [hOther q hq]
      exact MeasurableSet.empty
  rw [blackMutantRootMeasure, Measure.sum_apply _ hE, tsum_eq_single p]
  · rw [ite_eq_right hp, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion p) hE, he,
      Measure.prod_prod, Measure.count_singleton, mul_one]
  · intro q hq
    by_cases hr : RootPortRed q
    · simp [hr]
    · rw [ite_eq_right hr, Measure.smul_apply, Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion q) hE,
        hOther q hq, measure_empty, smul_zero]

/-- Forgetting the literal offspring mark is precisely the original
cut-root angular measure with its offspring size bias. -/
theorem map_forgetBlackMutant :
    blackMutantRootMeasure.map forgetBlackMutant =
      cutRootMeasure.withDensity (fun d => ((blackPorts d.1 - 1 : ℕ) : ℝ≥0∞)) := by
  classical
  ext s hs
  let k (d : RootBlobSeed) : ℝ≥0∞ := ((blackPorts d.1 - 1 : ℕ) : ℝ≥0∞)
  have hk : Measurable k := (measurable_of_countable (f := fun n : ℕ => ((n-1 : ℕ) : ℝ≥0∞))).comp
    measurable_blackPortsSeed
  change (blackMutantRootMeasure.map forgetBlackMutant) s = cutRootMeasure.withDensity k s
  rw [Measure.map_apply measurable_forgetBlackMutant hs, blackMutantRootMeasure,
    Measure.sum_apply _ (measurable_forgetBlackMutant hs), withDensity_apply _ hs,
    ← lintegral_indicator hs, cutRootMeasure, ← lintegral_indicator measurableSet_cutRootSeedSet,
    rootPatchMeasure, lintegral_sum_measure]
  apply tsum_congr
  intro p
  have hP : Measurable (cutRootSeedSet.indicator (s.indicator k)) :=
    (hk.indicator hs).indicator measurableSet_cutRootSeedSet
  rw [lintegral_smul_measure, lintegral_map hP (WP.V5.BC.measurable_sigma_inclusion p)]
  by_cases hp : RootPortRed p
  · rw [ite_eq_left hp]
    have he : (fun z : Coordinates p.shape => cutRootSeedSet.indicator (s.indicator k) ⟨p,z⟩) = 0 := by
      funext z
      have hz : (⟨p,z⟩ : RootBlobSeed) ∉ cutRootSeedSet := fun h => h hp
      exact indicator_of_notMem hz _
    rw [he]
    change (0 : ℝ≥0∞) = patchWeight p • (∫⁻ _ : Coordinates p.shape, (0 : ℝ≥0∞) ∂patchCellMeasure p)
    rw [lintegral_zero, smul_zero]
  · rw [ite_eq_right hp, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion p) (measurable_forgetBlackMutant hs)]
    have he : (Sigma.mk p) ⁻¹' (forgetBlackMutant ⁻¹' s) =
        ((Sigma.mk p) ⁻¹' s) ×ˢ (univ : Set (BlackOffspringPort p)) := by
      ext z
      simp only [mem_preimage, mem_prod, mem_univ, and_true, forgetBlackMutant]
    rw [he, Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      card_blackOffspringPort p hp]
    have he' (z : Coordinates p.shape) :
        cutRootSeedSet.indicator (s.indicator k) ⟨p,z⟩ =
          (((Sigma.mk p) ⁻¹' s).indicator (fun _ => ((blackPorts p - 1 : ℕ) : ℝ≥0∞))) z := by
      rw [indicator_of_mem (show (⟨p,z⟩ : RootBlobSeed) ∈ cutRootSeedSet from hp)]
      rfl
    simp_rw [he']
    rw [lintegral_indicator ((WP.V5.BC.measurable_sigma_inclusion p) hs), lintegral_const,
      Measure.restrict_apply_univ, mul_comm ((blackPorts p - 1 : ℕ) : ℝ≥0∞)]
    rfl

/-- The offspring number of the literal marked black root has the original
Kesten atom `k p_k`. The unnormalized total is exactly the published mean. -/
theorem blackMutantRootMeasure_offspring_atom (k : ℕ) :
    (blackMutantRootMeasure.map (fun d => blackPorts d.1 - 1)) {k} =
      (k : ℝ≥0∞) * rawOffspringWeight k := by
  let f (d : RootBlobSeed) := blackPorts d.1 - 1
  have hf : Measurable f := (measurable_of_countable (f := fun n : ℕ => n-1)).comp
    measurable_blackPortsSeed
  change (blackMutantRootMeasure.map (f ∘ forgetBlackMutant)) {k} = _
  rw [← Measure.map_map hf measurable_forgetBlackMutant, map_forgetBlackMutant,
    Measure.map_apply hf (measurableSet_singleton k), withDensity_apply _ (hf (measurableSet_singleton k))]
  have he : ∀ d ∈ f ⁻¹' ({k} : Set ℕ),
      ((blackPorts d.1 - 1 : ℕ) : ℝ≥0∞) = (k : ℝ≥0∞) := by
    intro d hd
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞)) (mem_singleton_iff.mp hd)
  rw [setLIntegral_congr_fun (hf (measurableSet_singleton k)) he, lintegral_const, Measure.restrict_apply_univ]
  have hSet : f ⁻¹' ({k} : Set ℕ) = (fun d : RootBlobSeed => blackPorts d.1) ⁻¹' {k + 1} := by
    ext d
    have hPositive := blackPorts_pos d.1
    change blackPorts d.1 - 1 = k ↔ blackPorts d.1 = k + 1
    omega
  rw [hSet, ← Measure.map_apply measurable_blackPortsSeed (measurableSet_singleton _),
    ← cutRootDegreeMeasure, cutRootDegreeMeasure_succ_atom]

theorem blackMutantRootMeasure_mass :
    blackMutantRootMeasure univ = ∑' k : ℕ, (k : ℝ≥0∞) * rawOffspringWeight k := by
  have hm : Measurable (fun d : BlackMutantRootSeed => blackPorts d.1 - 1) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    exact measurable_const (a := blackPorts p - 1)
  let Q := blackMutantRootMeasure.map (fun d => blackPorts d.1 - 1)
  calc
    blackMutantRootMeasure univ = Q univ := by
      dsimp only [Q]
      rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    _ = (Measure.sum (fun k => Q {k} • Measure.dirac k)) univ :=
      (congrArg (fun μ : Measure ℕ => μ univ) (Measure.sum_smul_dirac Q)).symm
    _ = ∑' k : ℕ, Q {k} := by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    _ = _ := tsum_congr blackMutantRootMeasure_offspring_atom

end WP.V5.Brownian.BC.OrdinaryOffspring
