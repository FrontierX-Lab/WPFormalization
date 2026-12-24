import Papers.WP.Proof.Spectral.Joint.MeasurableCoreTests
import Papers.WP.Proof.Spectral.Joint.MarkedPositive

/-! Spectral observables for the actual graph on a measurable family.
The countable enumeration only needs interval hit events and the joint
rank tests. Each positive eigenvalue is counted once, with its multiplicity. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.Representation
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}

namespace MeasurableCore
open PartialSpectral ActualOperator

variable {F : LiftedFamily group} (R : MeasurableCore F)


section
include R

private theorem measurable_hit (a b : ℝ) :
    MeasurableSet {Y | ∃ x ∈ positiveSpectrum F Y, a < x ∧ x < b} := by
  have he : {Y | ∃ x ∈ positiveSpectrum F Y, a < x ∧ x < b} =
      ⋃ p : ℚ, ⋃ (_ : max a 0 < (p : ℝ)), ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < b),
        {Y | ∃ x ∈ positiveSpectrum F Y, x ∈ Icc (p : ℝ) (q : ℝ)} := by
    ext Y
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, ha, hb⟩
      obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (max_lt ha hx.2)
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hb
      exact ⟨p, hp, q, hq', x, hx, hp'.le, hq.le⟩
    · rintro ⟨p, hp, q, hq, x, hx, h, k⟩
      exact ⟨x, hx, ((le_max_left _ _).trans_lt hp).trans_le h, k.trans_lt hq⟩
  rw [he]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun hp =>
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      R.window_measurable _ _ ((le_max_right _ _).trans_lt hp)

/-- The spectrum strictly above a given threshold may be empty. In that
case the infimum in the real line is zero. -/
theorem measurable_bottom (a : ℝ) :
    Measurable (fun Y => sInf (positiveSpectrum F Y ∩ Ioi a)) := by
  let S (Y : Ω) := positiveSpectrum F Y ∩ Ioi a
  have hm : MeasurableSet {Y | (S Y).Nonempty} := by
    have he : {Y | (S Y).Nonempty} =
        ⋃ n : ℕ, {Y | ∃ x ∈ positiveSpectrum F Y, a < x ∧ x < (n : ℝ)} := by
      ext Y
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, ha⟩
        obtain ⟨n, hn⟩ := exists_nat_gt x
        exact ⟨n, x, hx, ha, hn⟩
      · rintro ⟨n, x, hx, ha, _⟩
        exact ⟨x, hx, ha⟩
    rw [he]
    exact MeasurableSet.iUnion fun n => R.measurable_hit a n
  apply measurable_of_Iio
  intro b
  have he : (fun Y => sInf (S Y)) ⁻¹' Iio b =
      {Y | ∃ x ∈ positiveSpectrum F Y, a < x ∧ x < b} ∪
        ({Y | (S Y).Nonempty}ᶜ ∩ { _Y : Ω | (0 : ℝ) < b}) := by
    ext Y
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    have hl : BddBelow (S Y) := ⟨a, fun _ hx => le_of_lt hx.2⟩
    constructor
    · intro h
      by_cases hn : (S Y).Nonempty
      · obtain ⟨x, hx, hb⟩ := (csInf_lt_iff hl hn).mp h
        exact Or.inl ⟨x, hx.1, hx.2, hb⟩
      · rw [not_nonempty_iff_eq_empty.mp hn, Real.sInf_empty] at h
        exact Or.inr ⟨hn, h⟩
    · rintro (⟨x, hx, ha, hb⟩ | ⟨hn, hb⟩)
      · exact (csInf_le hl ⟨hx, ha⟩).trans_lt hb
      · rwa [not_nonempty_iff_eq_empty.mp hn, Real.sInf_empty]
  rw [he]
  exact (R.measurable_hit a b).union (hm.compl.inter
    (measurableSet_lt measurable_const measurable_const))

theorem gap_measurable : Measurable (fun Y => actualGapVariable F Y) := by
  convert R.measurable_bottom 0 using 1
  funext Y
  unfold actualGapVariable spectralGap spectralBottomOn positiveSpectrum
  rw [mean_zero_spectrum_positive, inter_assoc, inter_self]

end

private def clipEnergy (x : ℝ) : LowEnergy :=
  ⟨if x ∈ Ico (0 : ℝ) (1 / 4) then x else 0, by split <;> first | assumption | norm_num⟩

private theorem clip_measurable : Measurable clipEnergy :=
  by
    unfold clipEnergy
    apply Measurable.subtype_mk
    exact Measurable.ite measurableSet_Ico measurable_id measurable_const

def energySeq (F : LiftedFamily group) (n : ℕ) (Y : Ω) : LowEnergy :=
  clipEnergy (sInf (positiveSpectrum F Y ∩ Ioi (TopologicalSpace.denseSeq ℝ n)))

include R in
theorem measurable_energySeq (n : ℕ) : Measurable (energySeq F n) :=
  clip_measurable.comp (R.measurable_bottom _)

omit [MeasurableSpace Ω] in
theorem exists_energySeq (Y : Ω) (e : LowEnergy) (he : 0 < e.val)
    (h : IsEigenvalue (laplacian _ (F.graph Y)) e.val) :
    ∃ n, energySeq F n Y = e := by
  let A := laplacian _ (F.graph Y)
  have hs : e.val ∈ realSpectrum A := isEigenvalue_mem_realSpectrum A h
  have hi : IsIsolatedFiniteMultiplicityEigenvalue A e.val := by
    by_contra hn
    have h' : e.val ∈ essentialRealSpectrum A := ⟨hs, hn⟩
    exact not_le.mpr e.property.2
      (actual_essentialRealSpectrum_subset_quarter_ray _ (F.graph Y) h')
  obtain ⟨_, _, δ, hδ, hd⟩ := hi
  have hdense : Dense (range (TopologicalSpace.denseSeq ℝ)) :=
    TopologicalSpace.denseRange_denseSeq ℝ
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hdense.exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr (show e.val - δ < e.val by linarith))
  refine ⟨n, ?_⟩
  have hmin : IsLeast (positiveSpectrum F Y ∩ Ioi (TopologicalSpace.denseSeq ℝ n)) e.val := by
    refine ⟨⟨⟨hs, he⟩, hn.2⟩, ?_⟩
    intro z hz
    by_contra! hz'
    have hm : z ∈ realSpectrum A ∩ Ioo (e.val - δ) (e.val + δ) :=
      ⟨hz.1.1, hn.1.trans hz.2, by linarith⟩
    rw [hd, mem_singleton_iff] at hm
    exact hz'.ne hm
  unfold energySeq
  rw [hmin.csInf_eq]
  apply Subtype.ext
  exact ite_eq_left e.property

theorem measurable_count {X D : Type*} [MeasurableSpace X] [MeasurableSpace D]
    [MeasurableEq D] (v : ℕ → X → D) (hv : ∀ j, Measurable (v j))
    (g : X → D → ℝ≥0∞) (hg : ∀ j, Measurable (fun x => g x (v j x)))
    (hs : ∀ x d, g x d ≠ 0 → ∃ j, v j x = d) :
    Measurable (fun x => ∑' d, g x d) := by
  classical
  let First (x : X) (j : ℕ) := ∀ i < j, v i x ≠ v j x
  let w (x : X) (j : ℕ) := if First x j then g x (v j x) else 0
  have hm (j : ℕ) : Measurable (fun x => w x j) := by
    apply Measurable.ite _ (hg j) measurable_const
    change MeasurableSet {x | ∀ i < j, v i x ≠ v j x}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (hv i) (hv j)).compl
  have he (x : X) : (∑' d, g x d) = ∑' j, w x j := by
    have hf (j : Function.support (w x)) : First x j := by
      by_contra hn
      exact j.property (ite_eq_right hn)
    apply tsum_eq_tsum_of_ne_zero_bij (fun j => v j.val x)
    · intro i j hij
      apply Subtype.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact False.elim (hf j _ h hij)
      · exact h
      · exact False.elim (hf i _ h hij.symm)
    · intro d hd
      have hn := hs x d hd
      let j := Nat.find hn
      have hj : v j x = d := Nat.find_spec hn
      have hf' : First x j := by
        intro i hi hi'
        exact Nat.find_min hn hi (hi'.trans hj)
      have hj' : j ∈ Function.support (w x) := by
        change w x j ≠ 0
        dsimp only [w]
        rw [ite_eq_left hf', hj]
        exact hd
      exact ⟨⟨j, hj'⟩, hj⟩
    · intro j
      exact (ite_eq_left (hf j)).symm
  simp_rw [he]
  exact Measurable.tsum hm

theorem measurable_selected_sum {X : Type*} [MeasurableSpace X]
    (B : Set LowEnergy) (hB : MeasurableSet B) (m : X × ℝ → ℝ≥0∞) (hm : Measurable m)
    (v : ℕ → X → LowEnergy) (hv : ∀ j, Measurable (v j))
    (hs : ∀ Y (e : LowEnergy), 0 < e.val → m (Y, e.val) ≠ 0 → ∃ j, v j Y = e) :
    Measurable (fun Y => (Measure.sum fun e : LowEnergy =>
      if 0 < e.val then m (Y, e.val) • Measure.dirac e else 0) B) := by
  classical
  let g (Y : X) (e : LowEnergy) :=
    if 0 < e.val ∧ e ∈ B then m (Y, e.val) else 0
  have he (Y : X) : (Measure.sum fun e : LowEnergy =>
      if 0 < e.val then m (Y, e.val) • Measure.dirac e else 0) B = ∑' e, g Y e := by
    rw [Measure.sum_apply _ hB]
    apply tsum_congr
    intro e
    dsimp only [g]
    by_cases h : 0 < e.val
    · rw [ite_eq_left h, Measure.smul_apply, smul_eq_mul]
      by_cases h' : e ∈ B
      · rw [ite_eq_left ⟨h, h'⟩, Measure.dirac_apply_of_mem h', mul_one]
      · rw [ite_eq_right (fun he' => h' he'.2), Measure.dirac_apply' e hB,
          Set.indicator_of_notMem h', mul_zero]
    · rw [ite_eq_right h, ite_eq_right (fun he' => h he'.1)]
      rfl
  simp_rw [he]
  apply measurable_count v hv g
  · intro j
    have he := measurable_subtype_coe.comp (hv j)
    have mp : Measurable (fun y => (y, (v j y).val)) := measurable_id.prodMk he
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const he).inter (hv j hB)
    · exact hm.comp mp
    · exact measurable_const
  · intro Y e hn
    have hp : 0 < e.val ∧ e ∈ B := by
      by_contra h
      exact hn (ite_eq_right h)
    apply hs Y e hp.1
    simpa only [g, ite_eq_left hp] using hn

include R in
theorem low_measurable (B : Set LowEnergy) (hB : MeasurableSet B) :
    Measurable (fun Y => actualLowVariable F Y B) := by
  apply measurable_selected_sum B hB _ R.multiplicity_measurable
    (energySeq F) R.measurable_energySeq
  intro Y e hp hn
  apply exists_energySeq (F := F) Y e hp
  intro hb
  apply hn
  change multiplicity (laplacian _ (F.graph Y)) e.val = 0
  rw [PartialSpectral.multiplicity, hb,
    WP.V5.Spectral.FunnelSmallSpectrumProof.extendedDimension_bot]

end MeasurableCore

theorem spectralObservable_of_measurableCore (F : LiftedFamily group)
    (R : MeasurableCore F) : SpectralObservableSpecification F :=
  ⟨R.low_measurable, R.gap_measurable⟩

end WP.V5.Task2.CriticalMoving.Joint
