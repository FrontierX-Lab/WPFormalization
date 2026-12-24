import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divergence and a local estimate on intersections force recurrence.
We remove a fixed inner ball before estimating the second moment. The
relative displacement of overlapping events is then in the original
outer ball, so no regularity of the radial counting function is needed. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.FlowMoment

variable {G Ω : Type*} [Group G] [MeasurableSpace Ω]
variable {w d : G → ℝ} {A : G → Set Ω} {μ : Measure Ω} {C L R : ℝ}

omit [Group G] in
private theorem large_shell (hw : ∀ g, 0 ≤ w g) (hdiv : ¬Summable w)
    (hfin : ∀ R : ℝ, {g | d g ≤ R}.Finite) (L : ℝ) :
    ∃ (R : ℝ) (T S : Finset G), (∀ g, g ∈ T ↔ d g ≤ R) ∧ S ⊆ T ∧
      (∀ g ∈ S, L < d g) ∧ 0 < ∑ g ∈ T, w g ∧
      ∑ g ∈ T, w g ≤ 2 * ∑ g ∈ S, w g := by
  classical
  let D := (hfin L).toFinset
  have hex : ∃ F : Finset G, 2 * ∑ g ∈ D, w g < ∑ g ∈ F, w g := by
    by_contra! h
    exact hdiv (summable_of_sum_le hw h)
  obtain ⟨F, hF⟩ := hex
  obtain ⟨r, hr⟩ := (F.finite_toSet.image d).bddAbove
  let R := max r L
  let T := (hfin R).toFinset
  have ht (g : G) : g ∈ T ↔ d g ≤ R := (hfin R).mem_toFinset
  have h₁ : F ⊆ T := fun g hg => (ht g).2 ((hr ⟨g, hg, rfl⟩).trans (le_max_left _ _))
  have h₂ : D ⊆ T := fun g hg =>
    (ht g).2 (le_trans ((hfin L).mem_toFinset.mp hg) (le_max_right _ _))
  have h₃ := hF.trans_le (Finset.sum_le_sum_of_subset_of_nonneg h₁ (fun g _ _ => hw g))
  have h₄ : 0 ≤ ∑ g ∈ D, w g := Finset.sum_nonneg (fun g _ => hw g)
  refine ⟨R, T, T \ D, ht, Finset.sdiff_subset, ?_, by linarith, ?_⟩
  · intro g hg
    exact lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hg).2 ((hfin L).mem_toFinset.mpr h))
  · linarith [Finset.sum_sdiff (f := w) h₂]

private def term (w d : G → ℝ) (C R : ℝ) (g h : G) : ℝ :=
  if d (g⁻¹ * h) ≤ R then C * Real.exp C * w g * w (g⁻¹ * h) else 0

private theorem ordered_pair (hC : 0 < C) (hexp : ∀ g, w g = Real.exp (-d g))
    (hp : ∀ g h, d g ≤ d h → (A g ∩ A h).Nonempty →
      d (g⁻¹ * h) ≤ d h - d g + C ∧ μ.real (A g ∩ A h) ≤ C * w h)
    {g h : G} (hg : C ≤ d g) (hh : d h ≤ R) (hgh : d g ≤ d h) :
    μ.real (A g ∩ A h) ≤ term w d C R g h := by
  unfold term
  by_cases he : (A g ∩ A h).Nonempty
  · obtain ⟨h₁, h₂⟩ := hp g h hgh he
    rw [ite_eq_left (by linarith : d (g⁻¹ * h) ≤ R)]
    refine h₂.trans ?_
    rw [hexp, hexp, hexp, mul_assoc C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
  rw [not_nonempty_iff_eq_empty.mp he, measureReal_empty]
  split
  · rw [hexp, hexp]
    positivity
  exact le_rfl

private theorem sum_term (hC : 0 < C) (hw : ∀ g, 0 ≤ w g)
    (T S : Finset G) (ht : ∀ g, g ∈ T ↔ d g ≤ R) (hs : S ⊆ T) :
    ∑ g ∈ S, ∑ h ∈ S, term w d C R g h ≤
      C * Real.exp C * (∑ g ∈ T, w g) ^ 2 := by
  classical
  let M := ∑ g ∈ T, w g
  have hM : 0 ≤ M := Finset.sum_nonneg (fun g _ => hw g)
  have hrow (g : G) (_hg : g ∈ S) :
      ∑ h ∈ S, term w d C R g h ≤ C * Real.exp C * w g * M := by
    let F := S.filter fun h => d (g⁻¹ * h) ≤ R
    have hF : F.image (fun h => g⁻¹ * h) ⊆ T := by
      intro k hk
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
      exact (ht _).2 (Finset.mem_filter.mp hh).2
    have hh : ∑ h ∈ F, w (g⁻¹ * h) ≤ M := by
      rw [← Finset.sum_image (f := w) (g := fun h => g⁻¹ * h)
        (show InjOn _ (F : Set G) from fun _ _ _ _ h => mul_left_cancel h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hF (fun h _ _ => hw h)
    have := hw g
    unfold term
    rw [← Finset.sum_filter]
    exact (Finset.mul_sum _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_left hh (by positivity))
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun g _ _ => hw g)) (by positivity)) hM

private theorem pair_sum (hC : 0 < C) (hw : ∀ g, 0 ≤ w g)
    (hexp : ∀ g, w g = Real.exp (-d g))
    (hp : ∀ g h, d g ≤ d h → (A g ∩ A h).Nonempty →
      d (g⁻¹ * h) ≤ d h - d g + C ∧ μ.real (A g ∩ A h) ≤ C * w h)
    (T S : Finset G) (ht : ∀ g, g ∈ T ↔ d g ≤ R) (hs : S ⊆ T)
    (hl : ∀ g ∈ S, C ≤ d g) :
    ∑ g ∈ S, ∑ h ∈ S, μ.real (A g ∩ A h) ≤
      2 * (C * Real.exp C) * (∑ g ∈ T, w g) ^ 2 := by
  have hn (g h : G) : 0 ≤ term w d C R g h := by
    unfold term
    split
    · exact mul_nonneg (mul_nonneg (by positivity) (hw g)) (hw _)
    exact le_rfl
  have hh (g : G) (hg : g ∈ S) (h : G) (hh : h ∈ S) :
      μ.real (A g ∩ A h) ≤ term w d C R g h + term w d C R h g := by
    rcases le_total (d g) (d h) with ho | ho
    · exact (ordered_pair hC hexp hp (hl g hg) ((ht h).1 (hs hh)) ho).trans
        (le_add_of_nonneg_right (hn _ _))
    rw [inter_comm]
    exact (ordered_pair hC hexp hp (hl h hh) ((ht g).1 (hs hg)) ho).trans
      (le_add_of_nonneg_left (hn _ _))
  refine (Finset.sum_le_sum (fun g hg => Finset.sum_le_sum (hh g hg))).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm, ← two_mul, mul_assoc, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_term hC hw T S ht hs) (by norm_num)

variable [IsFiniteMeasure μ]

omit [Group G] in
omit [MeasurableSpace Ω] in
private theorem count_square (S : Finset G) (A : G → Set Ω) (x : Ω) :
    (∑ g ∈ S, (A g).indicator (1 : Ω → ℝ) x) ^ 2 =
      ∑ g ∈ S, ∑ h ∈ S, (A g ∩ A h).indicator (1 : Ω → ℝ) x := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun h _ => ?_))
  by_cases hg : x ∈ A g <;> by_cases hh : x ∈ A h <;> simp [indicator, hg, hh]

omit [Group G] in
private theorem moment_estimate (S : Finset G) (hm : ∀ g, MeasurableSet (A g))
    (t : ℝ) {U : Set Ω} (hu : MeasurableSet U) (hs : ∀ g ∈ S, A g ⊆ U) :
    2 * t * (∑ g ∈ S, μ.real (A g)) ≤
      t ^ 2 * μ.real U + ∑ g ∈ S, ∑ h ∈ S, μ.real (A g ∩ A h) := by
  let I (E : Set Ω) := E.indicator (1 : Ω → ℝ)
  have hi (E : Set Ω) (hE : MeasurableSet E) : Integrable (I E) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have hf (g : G) (_ : g ∈ S) := hi _ (hm g)
  have hk (g h : G) (_ : h ∈ S) := hi _ ((hm g).inter (hm h))
  have hv (g : G) (_ : g ∈ S) := integrable_finsetSum S (hk g)
  have h₀ := (integrable_finsetSum S hf).const_mul (2 * t)
  have h₁ := (hi U hu).const_mul (t ^ 2)
  have h₂ := integrable_finsetSum S hv
  have hj : ∫ x, 2 * t * (∑ g ∈ S, I (A g) x) ∂μ ≤
      ∫ x, t ^ 2 * I U x + ∑ g ∈ S, ∑ h ∈ S, I (A g ∩ A h) x ∂μ := by
    refine integral_mono h₀ (h₁.add h₂) ?_
    intro x
    change 2 * t * (∑ g ∈ S, I (A g) x) ≤
      t ^ 2 * I U x + ∑ g ∈ S, ∑ h ∈ S, I (A g ∩ A h) x
    unfold I
    rw [← count_square]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, Pi.one_apply]
      linarith [sq_nonneg (t - ∑ g ∈ S, (A g).indicator (1 : Ω → ℝ) x)]
    have hz : ∑ g ∈ S, (A g).indicator (1 : Ω → ℝ) x = 0 :=
      Finset.sum_eq_zero fun g hg => indicator_of_notMem (fun h => hx (hs g hg h)) _
    rw [indicator_of_notMem hx, hz]
    simp
  rw [integral_const_mul, integral_finsetSum S hf, integral_add h₁ h₂,
    integral_const_mul, integral_finsetSum S hv] at hj
  simp only [integral_finsetSum S (hk _), I, integral_indicator_one hu,
    integral_indicator_one (hm _), integral_indicator_one ((hm _).inter (hm _))] at hj
  exact hj

private theorem mass_lower {a b c m M : ℝ} (hc : 0 < c) (hb : 0 < b) (hM : 0 < M)
    (ha : c * M ≤ 2 * a) (hm : ∀ t : ℝ, 2 * t * a ≤ t ^ 2 * m + b * M ^ 2) :
    c ^ 2 / (4 * b) ≤ m := by
  let t := 2 * b * M / c
  have ht : 0 < t := by unfold t; positivity
  have h₁ : t * (c * M) ≤ t ^ 2 * m + b * M ^ 2 :=
    (mul_le_mul_of_nonneg_left ha ht.le).trans (by rw [← mul_assoc, mul_comm t]; exact hm t)
  have h₂ : 0 ≤ (4 * b * m - c ^ 2) * (b * M ^ 2) := by
    calc
      _ = c ^ 2 * (t ^ 2 * m + b * M ^ 2 - t * (c * M)) := by unfold t; field_simp; ring
      _ ≥ 0 := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h₁)
  have h₃ := nonneg_of_mul_nonneg_left h₂ (by positivity : 0 < b * M ^ 2)
  rw [div_le_iff₀ (by positivity : 0 < 4 * b)]
  linarith

private theorem tail_lower (hC : 0 < C) (hw : ∀ g, 0 ≤ w g) (hdiv : ¬Summable w)
    (hfin : ∀ R : ℝ, {g | d g ≤ R}.Finite) (hexp : ∀ g, w g = Real.exp (-d g))
    (hm : ∀ g, MeasurableSet (A g)) {c : ℝ} (hc : 0 < c) (hl : ∀ g, c * w g ≤ μ.real (A g))
    (hp : ∀ g h, d g ≤ d h → (A g ∩ A h).Nonempty →
      d (g⁻¹ * h) ≤ d h - d g + C ∧ μ.real (A g ∩ A h) ≤ C * w h)
    {U : Set Ω} (hu : MeasurableSet U) (hU : ∀ g, L < d g → A g ⊆ U) :
    c ^ 2 / (4 * (2 * (C * Real.exp C))) ≤ μ.real U := by
  obtain ⟨R, T, S, hT, hs, hL, ht, ha⟩ := large_shell hw hdiv hfin (max C L)
  have h₁ : ∀ g ∈ S, C ≤ d g := fun g hg =>
    (le_max_left C L).trans (hL g hg).le
  have h₂ : ∀ g ∈ S, A g ⊆ U := fun g hg =>
    hU g (lt_of_le_of_lt (le_max_right C L) (hL g hg))
  have h₃ : c * (∑ g ∈ T, w g) ≤ 2 * ∑ g ∈ S, μ.real (A g) := by
    refine (mul_le_mul_of_nonneg_left ha hc.le).trans ?_
    rw [mul_left_comm, Finset.mul_sum S w c]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun g _ => hl g)) (by norm_num)
  refine mass_lower hc (by positivity) ht h₃ ?_
  intro t
  exact (moment_estimate S hm t hu h₂).trans
    (add_le_add le_rfl (pair_sum hC hw hexp hp T S hT hs h₁))

/-- A positive lower bound for recurrence under radial divergence and
the ordered overlap estimate. The same bound holds in every tail. -/
theorem frequently_mem_measure_lower [Countable G] (μ : Measure Ω) [IsFiniteMeasure μ]
    (w d : G → ℝ) (A : G → Set Ω) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hw : ∀ g, 0 ≤ w g) (hdiv : ¬Summable w) (hd : ∀ g, 0 ≤ d g)
    (hfin : ∀ R : ℝ, {g | d g ≤ R}.Finite) (hexp : ∀ g, w g = Real.exp (-d g))
    (hm : ∀ g, MeasurableSet (A g)) (hl : ∀ g, c * w g ≤ μ.real (A g))
    (hp : ∀ g h, d g ≤ d h → (A g ∩ A h).Nonempty →
      d (g⁻¹ * h) ≤ d h - d g + C ∧ μ.real (A g ∩ A h) ≤ C * w h) :
    ENNReal.ofReal (c ^ 2 / (4 * (2 * (C * Real.exp C)))) ≤
      μ {x | ∃ᶠ g in cofinite, x ∈ A g} := by
  let U (n : ℕ) := ⋃ g : G, ⋃ (_ : n + d 1 < d g), A g
  have hmU (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.iUnion (fun g => MeasurableSet.iUnion (fun _ => hm g))
  have hle : Antitone U := by
    intro m n h x hx
    obtain ⟨g, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hg, ha⟩ := mem_iUnion.mp hx
    have h' : (m : ℝ) ≤ n := by exact_mod_cast h
    exact mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨lt_of_le_of_lt (add_le_add_left h' _) hg, ha⟩⟩
  have hs : (⋂ n, U n) ⊆ {x | ∃ᶠ g in cofinite, x ∈ A g} := by
    intro x hx
    refine frequently_iff.mpr ?_
    intro V hV
    obtain ⟨R, hr⟩ := ((mem_cofinite.mp hV).image d).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt R
    obtain ⟨g, h⟩ := mem_iUnion.mp (mem_iInter.mp hx n)
    obtain ⟨hg, ha⟩ := mem_iUnion.mp h
    refine ⟨g, ?_, ha⟩
    by_contra hn'
    have h₀ : d g ≤ R := hr ⟨g, hn', rfl⟩
    linarith [hd 1]
  refine le_trans ?_ (measure_mono hs)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hmU n).nullMeasurableSet) hle ⟨0, measure_ne_top μ _⟩
  refine ge_of_tendsto ht (Eventually.of_forall (fun n => ?_))
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ (U n))).mpr
  refine tail_lower (L := n + d 1) hC hw hdiv hfin hexp hm hc hl hp (hmU n) ?_
  exact fun g hg => subset_iUnion_of_subset g (subset_iUnion_of_subset hg Subset.rfl)

/-- The recurrent set has nonzero measure. -/
theorem frequently_mem_measure_ne_zero [Countable G] (μ : Measure Ω) [IsFiniteMeasure μ]
    (w d : G → ℝ) (A : G → Set Ω) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hw : ∀ g, 0 ≤ w g) (hdiv : ¬Summable w) (hd : ∀ g, 0 ≤ d g)
    (hfin : ∀ R : ℝ, {g | d g ≤ R}.Finite) (hexp : ∀ g, w g = Real.exp (-d g))
    (hm : ∀ g, MeasurableSet (A g)) (hl : ∀ g, c * w g ≤ μ.real (A g))
    (hp : ∀ g h, d g ≤ d h → (A g ∩ A h).Nonempty →
      d (g⁻¹ * h) ≤ d h - d g + C ∧ μ.real (A g ∩ A h) ≤ C * w h) :
    μ {x | ∃ᶠ g in cofinite, x ∈ A g} ≠ 0 := by
  have h := frequently_mem_measure_lower μ w d A hc hC hw hdiv hd hfin hexp hm hl hp
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) h).ne'

end WP.V5.FlowMoment
