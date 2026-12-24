import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelMeasurability

/-! Measurability of the literal RN formula in the natural product/sigma
carrier. No quotient sigma-algebra or supplied measurability field is used. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

/-- Coordinate reading on one actual shape, extended by zero off that shape. -/
def readCoordinates (s : Shape) (t : FiniteTree) : Coordinates s :=
  if h : t.1 = s then h ▸ t.2 else fun _ => 0

theorem measurable_readCoordinates (s : Shape) : Measurable (readCoordinates s) := by
  classical
  apply WP.V5.BC.measurable_sigma_sections
  intro u
  by_cases h : u = s
  · subst u
    convert (measurable_id : Measurable (fun x : Coordinates s => x)) using 1
    funext x
    simp [Function.comp_def, readCoordinates]
  · simpa only [Function.comp_def, readCoordinates, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Coordinates u => (fun _ : Fin s.numNodes => (0 : ℝ × ℝ))))

theorem measurableSet_shape (s : Shape) : MeasurableSet {t : FiniteTree | t.1 = s} := by
  classical
  have hm : Measurable (fun t : FiniteTree => decide (t.1 = s)) :=
    WP.V5.BC.measurable_sigma_sections _ fun u => by
      change Measurable (fun _ : Coordinates u => decide (u = s))
      exact measurable_const
  have ht := hm (show MeasurableSet ({true} : Set Bool) from (Set.to_countable _).measurableSet)
  convert ht using 1
  ext t
  simp

/-- Jointly variable incoming type and actual sigma-coded finite tree. -/
theorem measurableSet_admissible_tree :
    MeasurableSet {q : ℝ × FiniteTree | Admissible q.1 q.2.1 q.2.2} := by
  classical
  have heq : {q : ℝ × FiniteTree | Admissible q.1 q.2.1 q.2.2} =
      ⋃ s : Shape, {q | q.2.1 = s} ∩
        {q | Admissible q.1 s (readCoordinates s q.2)} := by
    ext q
    constructor
    · intro h
      apply mem_iUnion.mpr
      refine ⟨q.2.1, rfl, ?_⟩
      change Admissible q.1 q.2.1 (readCoordinates q.2.1 q.2)
      change Admissible q.1 q.2.1 q.2.2 at h
      simpa [readCoordinates] using h
    · intro h
      obtain ⟨s, hs, ha⟩ := mem_iUnion.mp h
      rcases q with ⟨θ, ⟨u, x⟩⟩
      change u = s at hs
      subst s
      change Admissible θ u (readCoordinates u ⟨u, x⟩) at ha
      change Admissible θ u x
      simpa [readCoordinates] using ha
  rw [heq]
  apply MeasurableSet.iUnion
  intro s
  exact ((measurableSet_shape s).preimage measurable_snd).inter
    ((measurableSet_admissible_joint s).preimage
      (measurable_fst.prodMk ((measurable_readCoordinates s).comp measurable_snd)))

theorem measurable_nonrootLeaves : Measurable nonrootLeaves :=
  WP.V5.BC.measurable_sigma_sections _ fun s => by
    change Measurable (fun _ : Coordinates s => s.numLeaves)
    exact measurable_const

theorem measurable_prefixMass (h : ℕ) : Measurable (prefixMass h) := by
  induction h with
  | zero => exact measurable_const
  | succ h ih =>
    have ht : Measurable (fun p : PrefixData (h + 1) => fun i : Fin h => p i.succ) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ
    exact (measurable_nonrootLeaves.comp (measurable_pi_apply (0 : Fin (h + 1))).snd.snd).add
      (ih.comp ht)

theorem measurable_prefixTerminal_joint (h : ℕ) :
    Measurable (fun q : ℝ × PrefixData h => prefixTerminal q.1 h q.2) := by
  induction h with
  | zero => exact measurable_fst
  | succ h ih =>
    have h0 := (measurable_pi_apply (0 : Fin (h + 1))).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × PrefixData (h + 1) → _))
    have ht : Measurable (fun q : ℝ × PrefixData (h + 1) => fun i : Fin h => q.2 i.succ) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.succ).comp measurable_snd
    exact ih.comp (h0.snd.fst.snd.prodMk ht)

theorem measurableSet_prefixAdmissible_joint (h : ℕ) :
    MeasurableSet {q : ℝ × PrefixData h | PrefixAdmissible q.1 h q.2} := by
  induction h with
  | zero =>
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  | succ h ih =>
    have h0 := (measurable_pi_apply (0 : Fin (h + 1))).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × PrefixData (h + 1) → _))
    have ha := h0.snd.fst.fst
    have hb := h0.snd.fst.snd
    have hs := ha.add hb
    have ht : Measurable (fun q : ℝ × PrefixData (h + 1) => fun i : Fin h => q.2 i.succ) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.succ).comp measurable_snd
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_fst hs).inter
      ((measurableSet_lt hs measurable_const).inter
      ((measurableSet_admissible_tree.preimage (ha.prodMk h0.snd.snd)).inter
      (ih.preimage (hb.prodMk ht))))))

theorem measurable_treeCoefficient_joint :
    Measurable (fun q : ℕ × ℝ => treeCoefficient q.1 q.2) := by
  apply measurable_from_prod_countable_right
  intro N
  change Measurable (treeCoefficient N)
  rw [← show WP.V5.BC.treeCoefficient N = treeCoefficient N from funext (legacy_treeCoefficient N)]
  exact WP.V5.BC.measurable_treeCoefficient N

/-- This closes hR in the original exact ordered-step RN type. -/
theorem measurable_prefixRNDensity (θ : ℝ) (N h : ℕ) :
    Measurable (prefixRNDensity θ N h) := by
  classical
  have hM := measurable_prefixMass h
  have hK := hM.const_sub N
  have ht : Measurable (prefixTerminal θ h) :=
    (measurable_prefixTerminal_joint h).comp (measurable_const.prodMk measurable_id)
  have hdom : MeasurableSet {p : PrefixData h |
      PrefixAdmissible θ h p ∧ prefixMass h p < N} :=
    ((measurableSet_prefixAdmissible_joint h).preimage
      (measurable_const.prodMk measurable_id)).inter (measurableSet_lt hM measurable_const)
  have hcount : Measurable (fun p : PrefixData h => ((N - prefixMass h p : ℕ) : ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp hK
  have hpow : Measurable (fun p : PrefixData h => ENNReal.ofReal xiCrit ^ (N - prefixMass h p)) :=
    (measurable_of_countable (fun k : ℕ => ENNReal.ofReal xiCrit ^ k)).comp hK
  have hcoef : Measurable (fun p : PrefixData h =>
      treeCoefficient (N - prefixMass h p) (prefixTerminal θ h p)) :=
    measurable_treeCoefficient_joint.comp (hK.prodMk ht)
  unfold prefixRNDensity
  exact Measurable.ite hdom
    ((hcount.div_const _).mul
      (((hpow.mul hcoef).div ((measurable_H.comp ht).ennreal_ofReal)).div_const _))
    measurable_const

/-- Exact RN calculation now needs only the local-product/Markov cylinder bridge. -/
theorem actual_step_prefix_RN (θ : SpineType) (N h : ℕ)
    (hMarkov : (WP.V5.BC.infinitePrefixMeasure θ.val h).map (legacyPrefixToData h) =
      prefixMeasure h θ.val) :
    finiteLivePrefixFromCells θ.val N h =
      (prefixMeasure h θ.val).withDensity (prefixRNDensity θ.val N h) :=
  Common.actual_step_prefix_RN θ N h (measurable_prefixRNDensity θ.val N h) hMarkov

end WP.V5.Brownian.BC.Common.Followup
