import Papers.WP.Proof.Spectral.Joint.SpectralFamily
import Papers.WP.Proof.Spectral.Joint.MarkedPositive
import Papers.WP.Proof.Spectral.Joint.MarkedRank

/-! An ordinary marked-family criterion for spectral Borel regularity.
The bounded resolvent is linked to the SPECIFIED actual closed PDE graph.
There is no free eigenvalue/trace/energy assignment. Existence of a marked
Hilbert trivialization and norm-resolvent continuity remains a separate
classical elliptic/geometric realization obligation. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.Representation
universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}

/-- The conventional marked Teichmuller presentation, Borel quotient descent,
common Hilbert realization, and CONTINUITY OF THE ACTUAL negative resolvent.
The inverse identities refer directly to the actual graph, rather than to an
arbitrary operator parameter. No inhabitant is supplied. -/
structure MarkedResolventSpecification (F : LiftedFamily group) where
  Marked : Type v
  [markedTopology : TopologicalSpace Marked]
  [markedMeasurable : MeasurableSpace Marked]
  [markedBorel : BorelSpace Marked]
  [markedSecondCountable : SecondCountableTopology Marked]
  forget : Marked → Ω
  forget_surjective : Function.Surjective forget
  forget_measurable : Measurable forget
  measurableSet_descend : ∀ B : Set Ω,
    MeasurableSet (forget ⁻¹' B) → MeasurableSet B
  Hilbert : Type w
  [hilbertNorm : NormedAddCommGroup Hilbert]
  [hilbertInner : InnerProductSpace ℂ Hilbert]
  [hilbertComplete : CompleteSpace Hilbert]
  unitary : ∀ Y : Marked,
    ActualOperator.H (F.lift (forget Y)).group ≃ₗᵢ[ℂ] Hilbert
  resolvent : Marked → Hilbert →L[ℂ] Hilbert
  continuous_resolvent : Continuous resolvent
  inverse : ∀ Y : Marked,
    let graph := (ActualOperator.closedDifferentialGraph (F.lift (forget Y)).group).map
      ((unitary Y).toLinearMap.prodMap (unitary Y).toLinearMap)
    (∀ v : Hilbert, (resolvent Y v, v - resolvent Y v) ∈ graph) ∧
    (∀ p ∈ graph, resolvent Y (p.2 + p.1) = p.1)

namespace MarkedResolventSpecification
open PartialSpectral ActualOperator
attribute [local instance] markedTopology markedMeasurable markedBorel markedSecondCountable
  hilbertNorm hilbertInner hilbertComplete

variable {F : LiftedFamily group} (R : MarkedResolventSpecification.{u, v, w} F)

/-- In the original quotient coordinates the given resolvent inverts the actual
closed Laplacian shifted by one, on both sides. -/
theorem actual_inverse (Y : R.Marked) :
    let A := laplacian _ (F.graph (R.forget Y))
    let T := (R.unitary Y).conjStarAlgEquiv.symm (R.resolvent Y)
    (∀ y, ∃ hy : T y ∈ A.domain, A ⟨T y, hy⟩ - (-1 : ℂ) • T y = y) ∧
    (∀ x : A.domain, T (A x - (-1 : ℂ) • x.val) = x.val) := by
  let A := laplacian _ (F.graph (R.forget Y))
  let U := R.unitary Y
  let T := U.conjStarAlgEquiv.symm (R.resolvent Y)
  have hg := R.inverse Y
  rw [← laplacian_graph _ (F.graph (R.forget Y))] at hg
  constructor
  · intro y
    obtain ⟨p, hp, he⟩ := Submodule.mem_map.mp (hg.1 (U y))
    obtain ⟨x, rfl⟩ := A.mem_graph_iff'.mp hp
    have hf : U x = R.resolvent Y (U y) := congrArg Prod.fst he
    have hs : U (A x) = U y - R.resolvent Y (U y) := congrArg Prod.snd he
    have heq : T y = x := by
      change U.symm (R.resolvent Y (U y)) = _
      rw [← hf, U.symm_apply_apply]
    change ∃ hy : T y ∈ A.domain, A ⟨T y, hy⟩ - (-1 : ℂ) • T y = y
    rw [heq]
    refine ⟨x.property, ?_⟩
    change A x - (-1 : ℂ) • x.val = y
    apply U.injective
    rw [neg_one_smul, sub_neg_eq_add, map_add, hs, hf, sub_add_cancel]
  · intro x
    have hg' := hg.2 (U x, U (A x)) (Submodule.mem_map.mpr ⟨_, A.mem_graph x, rfl⟩)
    change U.symm (R.resolvent Y (U (A x - (-1 : ℂ) • x.val))) = x
    rw [neg_one_smul, sub_neg_eq_add, map_add]
    exact U.symm_apply_eq.mpr hg'

theorem spectrum_iff (Y : R.Marked) (x : ℝ) (hx : 0 ≤ x) :
    x ∈ realSpectrum (laplacian _ (F.graph (R.forget Y))) ↔
      (((x : ℂ) + 1)⁻¹) ∈ spectrum ℂ (R.resolvent Y) := by
  let A := laplacian _ (F.graph (R.forget Y))
  let T := (R.unitary Y).conjStarAlgEquiv.symm (R.resolvent Y)
  have he : spectrum ℂ T = spectrum ℂ (R.resolvent Y) :=
    AlgEquiv.spectrum_eq (R.unitary Y).conjStarAlgEquiv.symm _
  rw [← he]
  have hz : ((x : ℂ) + 1)⁻¹ ≠ 0 := inv_ne_zero <| by
    exact_mod_cast (show x + 1 ≠ 0 by linarith)
  obtain ⟨hr, hl⟩ := R.actual_inverse Y
  constructor
  · intro h hn
    have h' := bounded_resolvent_inverse_shift_of_notMem_spectrum A (-1) _ hz T hr hl
      (spectrum.notMem_iff.mpr hn)
    rw [inv_inv, add_comm (-1), add_neg_cancel_right] at h'
    exact h h'
  · intro h hn
    apply bounded_resolvent_inverse_notMem_spectrum A (-1) _ hz T hr hl _ h
    rwa [inv_inv, add_comm (-1), add_neg_cancel_right]

theorem eigenspace_iff (Y : R.Marked) (x : ℝ)
    (y : ActualOperator.H (F.lift (R.forget Y)).group) :
    y ∈ eigenspace (laplacian _ (F.graph (R.forget Y))) x ↔
      ((x : ℂ) + 1) • R.resolvent Y (R.unitary Y y) = R.unitary Y y := by
  let A := laplacian _ (F.graph (R.forget Y))
  let U := R.unitary Y
  let T := U.conjStarAlgEquiv.symm (R.resolvent Y)
  have he (z : ActualOperator.H (F.lift (R.forget Y)).group) : U (T z) = R.resolvent Y (U z) :=
    U.apply_symm_apply _
  obtain ⟨hr, hl⟩ := R.actual_inverse Y
  rw [WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff]
  constructor
  · rintro ⟨hy, h⟩
    have hh : T (A ⟨y, hy⟩ - (-1 : ℂ) • y) = y := hl ⟨y, hy⟩
    change A ⟨y, hy⟩ = (x : ℂ) • y at h
    rw [h, neg_one_smul, sub_neg_eq_add] at hh
    change ((x : ℂ) + 1) • R.resolvent Y (U y) = U y
    rw [← he, ← map_smul, ← map_smul, add_smul, one_smul]
    exact congrArg U hh
  · intro h
    have heq : T (((x : ℂ) + 1) • y) = y := by
      apply U.injective
      rw [map_smul, map_smul, he]
      exact h
    obtain ⟨hy, ha⟩ := hr (((x : ℂ) + 1) • y)
    have hr' : ∃ hz : T (((x : ℂ) + 1) • y) ∈ A.domain,
        A ⟨T (((x : ℂ) + 1) • y), hz⟩ - (-1 : ℂ) • T (((x : ℂ) + 1) • y) =
          ((x : ℂ) + 1) • y := ⟨hy, ha⟩
    rw [heq] at hr'
    simp only [neg_one_smul, sub_neg_eq_add, add_smul, one_smul] at hr'
    obtain ⟨hz, hz'⟩ := hr'
    exact ⟨hz, add_right_cancel hz'⟩

def positiveSpectrum (Y : R.Marked) : Set ℝ :=
  realSpectrum (laplacian _ (F.graph (R.forget Y))) ∩ Ioi 0

private theorem closed_hit (a b : ℝ) (ha : 0 < a) :
    IsClosed {Y | ∃ x ∈ R.positiveSpectrum Y, x ∈ Icc a b} := by
  let g (p : R.Marked × Icc a b) := (((p.2.val : ℂ) + 1)⁻¹)
  have hg : Continuous g := by
    have hn (p : R.Marked × Icc a b) : (p.2.val : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show p.2.val + 1 ≠ 0 by linarith [p.2.property.1])
    exact Continuous.inv₀ (by fun_prop) hn
  let T (p : R.Marked × Icc a b) := algebraMap ℂ (R.Hilbert →L[ℂ] R.Hilbert) (g p) - R.resolvent p.1
  have ht : Continuous T :=
    ((continuous_algebraMap ℂ _).comp hg).sub (R.continuous_resolvent.comp continuous_fst)
  have he : {Y | ∃ x ∈ R.positiveSpectrum Y, x ∈ Icc a b} =
      Prod.fst '' (T ⁻¹' {t | IsUnit t})ᶜ := by
    ext Y
    constructor
    · rintro ⟨x, ⟨hx, hp⟩, hab⟩
      exact ⟨(Y, ⟨x, hab⟩), (R.spectrum_iff Y x (le_of_lt hp)).mp hx, rfl⟩
    · rintro ⟨⟨Z, x⟩, hx, rfl⟩
      have hp := ha.trans_le x.property.1
      exact ⟨x.val, ⟨(R.spectrum_iff Z _ hp.le).mpr hx, hp⟩, x.property⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (Units.isOpen.preimage ht).isClosed_compl

private theorem measurable_hit (a b : ℝ) :
    MeasurableSet {Y | ∃ x ∈ R.positiveSpectrum Y, a < x ∧ x < b} := by
  have he : {Y | ∃ x ∈ R.positiveSpectrum Y, a < x ∧ x < b} =
      ⋃ p : ℚ, ⋃ (_ : max a 0 < (p : ℝ)), ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < b),
        {Y | ∃ x ∈ R.positiveSpectrum Y, x ∈ Icc (p : ℝ) (q : ℝ)} := by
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
      (R.closed_hit _ _ ((le_max_right _ _).trans_lt hp)).measurableSet

/-- The spectrum strictly above a given threshold may be empty. In that
case the infimum in the real line is zero. -/
theorem measurable_bottom (a : ℝ) :
    Measurable (fun Y => sInf (R.positiveSpectrum Y ∩ Ioi a)) := by
  let S (Y : R.Marked) := R.positiveSpectrum Y ∩ Ioi a
  have hm : MeasurableSet {Y | (S Y).Nonempty} := by
    have he : {Y | (S Y).Nonempty} =
        ⋃ n : ℕ, {Y | ∃ x ∈ R.positiveSpectrum Y, a < x ∧ x < (n : ℝ)} := by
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
      {Y | ∃ x ∈ R.positiveSpectrum Y, a < x ∧ x < b} ∪
        ({Y | (S Y).Nonempty}ᶜ ∩ { _Y : R.Marked | (0 : ℝ) < b}) := by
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

theorem gap_measurable : Measurable (fun Y => actualGapVariable F (R.forget Y)) := by
  convert R.measurable_bottom 0 using 1
  funext Y
  unfold actualGapVariable spectralGap spectralBottomOn positiveSpectrum
  rw [mean_zero_spectrum_positive, inter_assoc, inter_self]

theorem multiplicity_measurable :
    Measurable (fun p : R.Marked × ℝ =>
      multiplicity (laplacian _ (F.graph (R.forget p.1))) p.2) := by
  cases isEmpty_or_nonempty R.Marked with
  | inl h =>
    exact Subsingleton.measurable
  | inr h =>
    obtain ⟨Y⟩ := h
    let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    let : TopologicalSpace.SeparableSpace R.Hilbert :=
      (R.unitary Y).surjective.denseRange.separableSpace (R.unitary Y).continuous
    let T (p : R.Marked × ℝ) : R.Hilbert →L[ℂ] R.Hilbert :=
      ((p.2 : ℂ) + 1) • R.resolvent p.1 - 1
    have ht : Continuous T :=
      ((show Continuous (fun p : R.Marked × ℝ => ((p.2 : ℂ) + 1)) by fun_prop).smul
        (R.continuous_resolvent.comp continuous_fst)).sub
        continuous_const
    convert measurable_extendedDimension_ker ht using 1
    funext p
    let U := R.unitary p.1
    let V := eigenspace (laplacian _ (F.graph (R.forget p.1))) p.2
    have he (v) : v ∈ V ↔ U v ∈ (T p).ker := by
      change v ∈ V ↔ ((p.2 : ℂ) + 1) • R.resolvent p.1 (U v) - U v = 0
      rw [sub_eq_zero]
      exact R.eigenspace_iff p.1 p.2 v
    change extendedDimension V = extendedDimension (T p).ker
    unfold extendedDimension
    apply iSup_congr
    intro k
    have he' : (∃ v : Fin k → _, LinearIndependent ℂ v ∧ ∀ i, v i ∈ V) ↔
        (∃ v : Fin k → _, LinearIndependent ℂ v ∧ ∀ i, v i ∈ (T p).ker) := by
      constructor
      · rintro ⟨v, hv, hm⟩
        exact ⟨_, hv.map' U.toLinearMap (LinearMap.ker_eq_bot.mpr U.injective),
          fun i => (he (v i)).mp (hm i)⟩
      · rintro ⟨v, hv, hm⟩
        refine ⟨_, hv.map' U.symm.toLinearMap (LinearMap.ker_eq_bot.mpr U.symm.injective),
          fun i => (he (U.symm (v i))).mpr ?_⟩
        rw [U.apply_symm_apply]
        exact hm i
    rw [he']

private def clipEnergy (x : ℝ) : LowEnergy :=
  ⟨if x ∈ Ico (0 : ℝ) (1 / 4) then x else 0, by split <;> first | assumption | norm_num⟩

private theorem clip_measurable : Measurable clipEnergy :=
  by
    unfold clipEnergy
    apply Measurable.subtype_mk
    exact Measurable.ite measurableSet_Ico measurable_id measurable_const

def energySeq (n : ℕ) (Y : R.Marked) : LowEnergy :=
  clipEnergy (sInf (R.positiveSpectrum Y ∩ Ioi (TopologicalSpace.denseSeq ℝ n)))

theorem measurable_energySeq (n : ℕ) : Measurable (R.energySeq n) :=
  clip_measurable.comp (R.measurable_bottom _)

theorem exists_energySeq (Y : R.Marked) (e : LowEnergy) (he : 0 < e.val)
    (h : IsEigenvalue (laplacian _ (F.graph (R.forget Y))) e.val) :
    ∃ n, R.energySeq n Y = e := by
  let A := laplacian _ (F.graph (R.forget Y))
  have hs : e.val ∈ realSpectrum A := isEigenvalue_mem_realSpectrum A h
  have hi : IsIsolatedFiniteMultiplicityEigenvalue A e.val := by
    by_contra hn
    have h' : e.val ∈ essentialRealSpectrum A := ⟨hs, hn⟩
    exact not_le.mpr e.property.2
      (actual_essentialRealSpectrum_subset_quarter_ray _ (F.graph (R.forget Y)) h')
  obtain ⟨_, _, δ, hδ, hd⟩ := hi
  have hdense : Dense (range (TopologicalSpace.denseSeq ℝ)) :=
    TopologicalSpace.denseRange_denseSeq ℝ
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hdense.exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr (show e.val - δ < e.val by linarith))
  refine ⟨n, ?_⟩
  have hmin : IsLeast (R.positiveSpectrum Y ∩ Ioi (TopologicalSpace.denseSeq ℝ n)) e.val := by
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

private theorem measurable_count {X D : Type*} [MeasurableSpace X] [MeasurableSpace D]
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

private theorem measurable_selected_sum {X : Type*} [MeasurableSpace X]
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

theorem low_measurable (B : Set LowEnergy) (hB : MeasurableSet B) :
    Measurable (fun Y => actualLowVariable F (R.forget Y) B) := by
  apply measurable_selected_sum B hB _ R.multiplicity_measurable
    R.energySeq R.measurable_energySeq
  intro Y e hp hn
  apply R.exists_energySeq Y e hp
  intro hb
  apply hn
  change multiplicity (laplacian _ (F.graph (R.forget Y))) e.val = 0
  rw [PartialSpectral.multiplicity, hb,
    WP.V5.Spectral.FunnelSmallSpectrumProof.extendedDimension_bot]

end MarkedResolventSpecification

/-- The marked resolvent gives Borel observables on the quotient. The proof
tests the actual eigenspace ranks by projection, enumerates isolated positive
low energies, and takes the uncapped spectral bottom off the constants. -/
theorem spectralObservable_of_markedResolvent (F : LiftedFamily group)
    (R : MarkedResolventSpecification.{u, v, w} F) :
    SpectralObservableSpecification F := by
  constructor
  · intro B hB C hC
    exact R.measurableSet_descend _ (R.low_measurable B hB hC)
  · intro C hC
    exact R.measurableSet_descend _ (R.gap_measurable hC)

end WP.V5.Task2.CriticalMoving.Joint
