import Papers.WP.Proof.Local.SourceRootFunctional.SublinearFixedPattern
import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingWeight
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralIdentification

/-! Exact conversion from the original ordered separating sum to the
fixed-pattern weight. One labeled cusp on a pair of pants supplies stable
carrier bookkeeping, with the parent normalization removed explicitly. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace WP.V5.Spectral.SublinearSeparating

open WP WP.External WP.V5.RootFunctional WP.V5.Stage1.BoundaryGraph
open WP.V5.Spectral.RawFollowup Finset
open scoped Classical
universe u v

private abbrev Allocation := WP.V5.Task2.CriticalMoving.ComplementaryAllocation

/-- The two labeled sides remain ordered, including at a genus tie. -/
def separatingGenus {g : ℕ} (h : Fin (g + 1)) : Fin 2 → ℕ :=
  ![(h : ℕ), g - (h : ℕ)]

private def representativeCusps {g : ℕ} (n : ℕ) (h : Fin (g + 1)) : Fin 2 → ℕ :=
  if (h : ℕ) = 0 then ![2, n - 2] else ![n - 2, 2]

/-- Add the normalized trivalent carrier to the degree-one pattern. The
exterior genera, exterior cusps, and topological maximal-root choice remain
the separating ones. -/
def separatingCarrier {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n) (h : Fin (g + 1)) :
    Allocation where
  g := g
  n := n + 1
  carrierGenus := 0
  carrierCusps := 1
  slots := 2
  selfPairs := 0
  blocks := 2
  degree := fun _ => 1
  genus := separatingGenus h
  cusps := representativeCusps n h
  root := if (h : ℕ) ≤ g - (h : ℕ) then 1 else 0
  slots_pos := by decide
  degree_pos := by intro; decide
  slot_budget := by norm_num [Fin.sum_univ_two]
  genus_budget := by
    have hh : (h : ℕ) ≤ g := Nat.le_of_lt_succ h.isLt
    simp only [Fin.sum_univ_two, separatingGenus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.cast_sub hh, Nat.cast_ofNat, Nat.cast_zero]
    omega
  cusp_budget := by
    unfold representativeCusps
    split <;> simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> omega
  carrier_stable := by decide
  component_stable := by
    intro i
    have hh : (h : ℕ) ≤ g := Nat.le_of_lt_succ h.isLt
    fin_cases i
    · change 1 ≤ 2 * ((h : ℕ) : ℤ) + (representativeCusps n h 0 : ℤ) + 1 - 2
      unfold representativeCusps
      split <;> simp only [Matrix.cons_val_zero, Nat.cast_sub hn, Nat.cast_ofNat] <;> omega
    · change 1 ≤ 2 * ((g - (h : ℕ) : ℕ) : ℤ) + (representativeCusps n h 1 : ℤ) + 1 - 2
      unfold representativeCusps
      split <;> simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_sub hh,
        Nat.cast_sub hn, Nat.cast_ofNat] <;> omega
  root_stable_before_cusps := by
    have hh : (h : ℕ) ≤ g := Nat.le_of_lt_succ h.isLt
    unfold separatingGenus
    split <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.cast_sub hh] <;> omega
  root_maximal := by
    intro i
    have hh : (h : ℕ) ≤ g := Nat.le_of_lt_succ h.isLt
    fin_cases i
    · change 2 * ((h : ℕ) : ℤ) - 2 + 1 ≤
        2 * (separatingGenus h (if (h : ℕ) ≤ g - (h : ℕ) then 1 else 0) : ℤ) - 2 + 1
      unfold separatingGenus
      split <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Nat.cast_sub hh] <;> omega
    · change 2 * ((g - (h : ℕ) : ℕ) : ℤ) - 2 + 1 ≤
        2 * (separatingGenus h (if (h : ℕ) ≤ g - (h : ℕ) then 1 else 0) : ℤ) - 2 + 1
      unfold separatingGenus
      split <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Nat.cast_sub hh] <;> omega

/-- All allowed exterior cusp allocations in a fixed genus fiber. -/
def separatingLabelFiber {g n : ℕ} (h : Fin (g + 1)) : Finset (Fin 2 →₀ ℕ) :=
  (finsuppAntidiag (univ : Finset (Fin 2)) n).filter
    (fun f => ∀ i, Stable (separatingGenus h i) (1 + f i))

private def separatingLabels {n : ℕ} (a : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(a : ℕ), n - (a : ℕ)]

private theorem separatingLabels_zero {n : ℕ} (a : Fin (n + 1)) :
    separatingLabels a 0 = (a : ℕ) := by
  simp [separatingLabels]

private theorem separatingLabels_one {n : ℕ} (a : Fin (n + 1)) :
    separatingLabels a 1 = n - (a : ℕ) := by
  simp [separatingLabels]

private theorem separatingLabels_mem {g n : ℕ} (q : SeparatingAllocation g n) :
    separatingLabels q.val.2 ∈ separatingLabelFiber (n := n) q.val.1 := by
  rw [separatingLabelFiber, mem_filter, mem_finsuppAntidiag]
  have ha : (q.val.2 : ℕ) ≤ n := Nat.le_of_lt_succ q.val.2.isLt
  refine ⟨⟨?_, subset_univ _⟩, ?_⟩
  · simp only [Fin.sum_univ_two, separatingLabels_zero, separatingLabels_one]
    omega
  · intro i
    fin_cases i
    · simpa [separatingGenus, separatingLabels_zero, Nat.add_comm] using left_stable q
    · simpa [separatingGenus, separatingLabels_one, Nat.add_comm] using right_stable q

private def separatingFiberInverse {g n : ℕ}
    (q : Σ h : Fin (g + 1), (separatingLabelFiber (n := n) h : Type)) :
    SeparatingAllocation g n := by
  have hn := (mem_filter.mp q.2.property).1
  have hs := (mem_filter.mp q.2.property).2
  have hsum : q.2.val 0 + q.2.val 1 = n := by
    simpa only [Fin.sum_univ_two] using (mem_finsuppAntidiag.mp hn).1
  refine ⟨(q.1, ⟨q.2.val 0, by omega⟩), ?_⟩
  have h₀ := hs 0
  have h₁ := hs 1
  simp only [separatingGenus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Stable] at h₀ h₁
  change 3 ≤ 2 * (q.1 : ℕ) + q.2.val 0 + 1 ∧
    3 ≤ 2 * (g - (q.1 : ℕ)) + (n - q.2.val 0) + 1
  omega

/-- Exact finite fiber decomposition of the original ordered allocation
type. No central term is split or discarded. -/
def separatingFiberEquiv (g n : ℕ) :
    SeparatingAllocation g n ≃ Σ h : Fin (g + 1), (separatingLabelFiber (n := n) h : Type) where
  toFun q := ⟨q.val.1, ⟨separatingLabels q.val.2, separatingLabels_mem q⟩⟩
  invFun := separatingFiberInverse
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact separatingLabels_zero _
  right_inv q := by
    obtain ⟨h, f⟩ := q
    obtain ⟨hn, _⟩ := mem_filter.mp f.property
    have hsum : f.val 0 + f.val 1 = n := by
      simpa only [Fin.sum_univ_two] using (mem_finsuppAntidiag.mp hn).1
    refine Sigma.ext ?_ ?_
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      ext i
      fin_cases i
      · exact separatingLabels_zero _
      · change separatingLabels _ 1 = f.val 1
        rw [separatingLabels_one]
        change n - f.val 0 = f.val 1
        omega

open WP.V5.CoefficientsVolume
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

/-- The added stable carrier has the original pair-of-pants volume one. -/
private theorem pants_cusp_volume (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) :
    cuspVolume G 0 3 = 1 := by
  rw [Geometry.cuspVolume_eq_volumeModel P G 0 3 (by decide)]
  unfold volumeModel
  change mixedBracket P 0 [0, 0, 0] = 1
  rw [mixedBracket_eq_scaled_normalized_zero]
  have hn := (initial_amplitudes P 0 ⟨le_rfl, y₀_pos.le⟩).1
  norm_num [dimension, hn]

private theorem separatingLabelDeficit {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (q : SeparatingAllocation g n) :
    labelledDeficit (separatingCarrier hg hn q.val.1) (separatingLabels q.val.2) =
      (separatingDeficit q : ℤ) + 1 := by
  have hh : (q.val.1 : ℕ) ≤ g := Nat.le_of_lt_succ q.val.1.isLt
  have ha : (q.val.2 : ℕ) ≤ n := Nat.le_of_lt_succ q.val.2.isLt
  have h₀ := left_complexity_pos q
  have h₁ := right_complexity_pos q
  let f (i : Fin 2) : ℤ := (separatingCarrier hg hn q.val.1).topologicalIndex i +
    (separatingLabels q.val.2 i : ℤ) - 1
  have hf₀ : f 0 = (leftComplexity q : ℤ) - 1 := by
    have h' := left_stable q
    unfold leftComplexity complexity
    change 2 * ((q.val.1 : ℕ) : ℤ) - 2 + 1 + (separatingLabels q.val.2 0 : ℤ) - 1 = _
    rw [separatingLabels_zero, Nat.cast_sub (by unfold Stable at h'; omega)]
    push_cast
    ring
  have hf₁ : f 1 = (rightComplexity q : ℤ) - 1 := by
    have h' := right_stable q
    unfold rightComplexity complexity
    change 2 * ((g - (q.val.1 : ℕ) : ℕ) : ℤ) - 2 + 1 + (separatingLabels q.val.2 1 : ℤ) - 1 = _
    have hsNat : 2 ≤ 2 * (g - (q.val.1 : ℕ)) + (n - (q.val.2 : ℕ) + 1) := by
      unfold Stable at h'
      omega
    rw [separatingLabels_one, Nat.cast_sub hsNat]
    push_cast [Nat.cast_sub hh, Nat.cast_sub ha]
    ring
  have hmax : ∀ hNE : (univ.image f).Nonempty,
      (univ.image f).max' hNE = max (f 0) (f 1) := by
    intro hNE
    apply le_antisymm
    · apply Finset.max'_le
      intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_max' _ _ (mem_image_of_mem _ (mem_univ (0 : Fin 2))))
        (Finset.le_max' _ _ (mem_image_of_mem _ (mem_univ (1 : Fin 2))))
  have hbudget : (leftComplexity q : ℤ) + (rightComplexity q : ℤ) =
      2 * (g : ℤ) + n - 2 := by
    have h := separating_complexity_budget q
    have h' : (leftComplexity q : ℤ) + (rightComplexity q : ℤ) = (complexity g n : ℤ) := by
      exact_mod_cast h
    rw [h', complexity, Nat.cast_sub (by omega)]
    push_cast
    ring
  change 2 * (g : ℤ) + (↑(n + 1 : ℕ) : ℤ) - 3 -
    (univ.image f).max' _ = _
  erw [hmax]
  rw [hf₀, hf₁, separating_deficit_eq, Nat.cast_min]
  push_cast
  omega

private def carrierSummand (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n r : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (h : Fin (g + 1)) (m : Fin 2 →₀ ℕ) : ℝ :=
  if (r : ℤ) + 1 ≤ labelledDeficit (separatingCarrier hg hn h) m then
    (((n + 1).factorial : ℝ) / ((m 0).factorial * (m 1).factorial)) *
      (cuspVolume G (h : ℕ) (1 + m 0) * cuspVolume G (g - (h : ℕ)) (1 + m 1)) /
      cuspVolume G g (n + 1)
  else 0

/-- The separating fiber fixes the two stable exterior genera and sums all
cusp labels with the same full deficit as the carrier dictionary. -/
private theorem carrierSummand_sum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n r : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) (h : Fin (g + 1)) :
    (∑ m : (separatingLabelFiber (n := n) h : Type), carrierSummand P G g n r hg hn h m.val) =
      sublinearTailWeight (separatingCarrier hg hn h) P G (r + 1) := by
  classical
  rw [Finset.sum_coe_sort, separatingLabelFiber, sum_filter]
  unfold sublinearTailWeight
  simp only [separatingCarrier, Nat.add_sub_cancel, Nat.factorial_one,
    Nat.cast_one, one_mul, pants_cusp_volume P G]
  apply sum_congr rfl
  intro m _
  unfold carrierSummand
  let p : Prop := ∀ i : Fin 2, Stable (separatingGenus h i) (1 + m i)
  let q : Prop := (r : ℤ) + 1 ≤ labelledDeficit (separatingCarrier hg hn h) m
  push_cast
  change (if p then
      if q then _ else 0
    else 0) = if p ∧ q then
      (((n + 1).factorial : ℝ) / ∏ i : Fin 2, ((m i).factorial : ℝ)) *
        (∏ i : Fin 2, cuspVolume G (separatingGenus h i) (1 + m i)) /
        cuspVolume G g (n + 1)
    else 0
  simp only [Fin.prod_univ_two, separatingGenus, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  by_cases hp : p <;> simp [hp]

/-- For the original ordered two-component kernel, insert one labeled cusp
on a volume-one carrier and divide out the adjacent parent normalization.
Both ordered placements and the central tie have exactly their original
multiplicity. -/
theorem ordered_separating_carrier_identity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n r : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    orderedSeparatingTail G g n r 0 =
      (cuspVolume G g (n + 1) / (((n : ℝ) + 1) * cuspVolume G g n)) *
        ∑ h : Fin (g + 1), sublinearTailWeight (separatingCarrier hg hn h) P G (r + 1) := by
  classical
  let scale := cuspVolume G g (n + 1) / (((n : ℝ) + 1) * cuspVolume G g n)
  unfold orderedSeparatingTail
  calc
    _ = ∑ m : Σ h : Fin (g + 1), (separatingLabelFiber (n := n) h : Type),
        scale * carrierSummand P G g n r hg hn m.1 m.2.val := by
      apply Fintype.sum_equiv (separatingFiberEquiv g n)
      intro q
      change _ = scale * carrierSummand P G g n r hg hn q.val.1 (separatingLabels q.val.2)
      unfold carrierSummand
      rw [separatingLabelDeficit hg hn q, separatingLabels_zero, separatingLabels_one,
        separatingWeight_zero G q]
      have hcut : (r : ℤ) + 1 ≤ (separatingDeficit q : ℤ) + 1 ↔ r ≤ separatingDeficit q := by
        rw [add_le_add_iff_right, Int.ofNat_le]
      simp only [hcut, Nat.add_comm 1]
      by_cases hr : r ≤ separatingDeficit q
      · simp only [ite_eq_left hr]
        let a := (q.val.2 : ℕ)
        have ha : a ≤ n := Nat.le_of_lt_succ q.val.2.isLt
        have hfact : (n.choose a : ℝ) * (a.factorial : ℝ) * ((n - a).factorial : ℝ) =
            n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
        have hV₀ : 0 < cuspVolume G g n :=
          actual_cusp_volume_positive P G g n (by unfold Stable; omega) (by omega)
        have hV₁ : 0 < cuspVolume G g (n + 1) :=
          actual_cusp_volume_positive P G g (n + 1) (by unfold Stable; omega) (by omega)
        dsimp only [scale]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← hfact]
        field_simp [hV₀.ne', hV₁.ne', show (a.factorial : ℝ) ≠ 0 by positivity,
          show ((n - a).factorial : ℝ) ≠ 0 by positivity]
        <;> ring
      · simp [hr]
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.sum_sigma]
      congr 1
      apply sum_congr rfl
      intro h _
      exact carrierSummand_sum P G g n r hg hn h

end WP.V5.Spectral.SublinearSeparating
