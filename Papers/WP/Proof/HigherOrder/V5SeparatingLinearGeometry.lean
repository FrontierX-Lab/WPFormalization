import Papers.WP.Proof.HigherOrder.V5SeparatingJointPrefix
import Papers.WP.Proof.HigherOrder.SeparatingSourceDecomposition

/-! Exact low/central source identities in the actual linear-weight region.
The old square-window wrappers are not used. All retained large children
are validated by an explicit genus cutoff proved from the linear region. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma linear_weight_parent_genus_large (g p L : ℕ) (M A a : ℝ)
    (hAM : 2 * A ≤ M) (ha : 0 < a) (haA : a ≤ A) (hh : 1 ≤ complexity g p)
    (hsmall : exponentialOrderScale M a p L / (complexity g p : ℝ) < 1 / 2) : L + 1 < g := by
  have hhR : (0 : ℝ) < complexity g p := by exact_mod_cast (show 0 < complexity g p by omega)
  have hm : 2 * a ≤ M := by linarith
  have hscale : (p : ℝ) + 2 * L ≤ exponentialOrderScale M a p L := by
    have ht : 2 * (L : ℝ) ≤ M * L / a := by
      apply (le_div_iff₀ ha).mpr
      nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg L)]
    unfold exponentialOrderScale
    linarith
  have hz1 : exponentialOrderScale M a p L / (complexity g p : ℝ) < 1 := hsmall.trans_le (by norm_num)
  have hz : exponentialOrderScale M a p L < complexity g p := by
    simpa only [one_mul] using (div_lt_iff₀ hhR).mp hz1
  have hn : p + 2 * L < complexity g p := by exact_mod_cast hscale.trans_lt hz
  unfold complexity at hn
  omega

lemma low_loss_split_child_valid_of_genus (g p j s L : ℕ) (hg : L + 1 < g)
    (hr : 2 * j + s ≤ L) (hs : s < p) : j ≤ g ∧ Stable (g - j) (p - s) := by
  unfold Stable
  omega

lemma recursiveSeparatingWeightedLow_remainder_identity_of_genus
    (P : PsiTheory) (g t L : ℕ) (d : List ℕ) (hL : 1 ≤ L) (hg : L + 1 < g)
    (Y z : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    recursiveSeparatingWeightedLow P g t L d Y -
      truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L - 1) t d) L z =
      ∑ j ∈ Finset.range L, ∑ I ∈ (Finset.range d.length).powerset,
        if Stable j (I.card + 1) ∧ 2 ≤ 2 * j + I.card ∧ 2 * j + I.card ≤ L - 1 then
          ∑' l : ℕ, weight Y l * (separatingAtomValue P g t d Y j I l -
            truncationValue (separatingAtomSeries P Y t d j I l) L z) else 0 := by
  have hformal : truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L - 1) t d) L z =
      ∑ j ∈ Finset.range L, ∑ I ∈ (Finset.range d.length).powerset,
        if Stable j (I.card + 1) ∧ 2 ≤ 2 * j + I.card ∧ 2 * j + I.card ≤ L - 1 then
          truncationValue (coefficientSum (fun l => PowerSeries.C (weight Y l) * separatingAtomSeries P Y t d j I l)) L z else 0 := by
    rw [separatingSeries_eq_guarded_atom_sum P t (L - 1) d Y hY,
      Nat.sub_add_cancel hL, truncationValue_finset_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [truncationValue_finset_sum]
    apply Finset.sum_congr rfl
    intro I hI
    split_ifs
    · rfl
    · simp only [truncationValue, map_zero, zero_mul, Finset.sum_const_zero]
  rw [hformal]
  simp only [recursiveSeparatingWeightedLow, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro I hI
  split_ifs with hguard
  · have hIs := Finset.mem_powerset.mp hI
    have hcard : I.card < d.length + 1 := by
      have ht := Finset.card_le_card hIs
      simp only [Finset.card_range] at ht
      omega
    obtain ⟨hjg, hlarge⟩ := low_loss_split_child_valid_of_genus g (d.length + 1) j I.card L hg (by omega) hcard
    exact (separating_atom_remainder_hasSum P g t j L d I hIs hjg hguard.1 hlarge Y z hY).tsum_eq.symm
  · ring

lemma recursiveSeparatingLow_eq_atoms_of_genus
    (P : PsiTheory) (g t l L : ℕ) (d : List ℕ) (hL : 1 ≤ L) (hg : L + 1 < g)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    recursiveSeparatingLow P g (t + l) L d Y =
      ∑ j ∈ Finset.range L, ∑ I ∈ (Finset.range d.length).powerset,
        if Stable j (I.card + 1) ∧ 2 ≤ 2 * j + I.card ∧ 2 * j + I.card ≤ L - 1 then
          separatingAtomValue P g t d Y j I l else 0 := by
  have hbig : recursiveSeparatingLow P g (t + l) L d Y =
      ∑ j ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range d.length).powerset,
        if Stable j (I.card + 1) ∧ 2 ≤ 2 * j + I.card ∧ 2 * j + I.card ≤ L - 1 then
          separatingAtomValue P g t d Y j I l else 0 := by
    unfold recursiveSeparatingLow
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I hI
    have hIs := Finset.mem_powerset.mp hI
    have hcard : I.card < d.length + 1 := by
      have ht := Finset.card_le_card hIs
      simp only [Finset.card_range] at ht
      omega
    have hiff : (2 ≤ 2 * j + I.card ∧ 2 * j + I.card < L) ↔
        Stable j (I.card + 1) ∧ 2 ≤ 2 * j + I.card ∧ 2 * j + I.card ≤ L - 1 := by unfold Stable; omega
    by_cases hguard : 2 ≤ 2 * j + I.card ∧ 2 * j + I.card < L
    · simp only [ite_eq_left hguard, ite_eq_left (hiff.mp hguard)]
      obtain ⟨hjg, hlarge⟩ := low_loss_split_child_valid_of_genus g (d.length + 1) j I.card L hg (by omega) hcard
      exact (separatingAtomValue_eq_secondSeparating_node_sum P g t j l d I hjg hIs hlarge Y hY).symm
    · simp only [ite_eq_right hguard, ite_eq_right (fun h => hguard (hiff.mpr h)), Finset.sum_const_zero]
  rw [hbig]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : L ≤ g + 1))
  intro j hj hjnot
  have hjL : L ≤ j := by simpa only [Finset.mem_range, not_lt] using hjnot
  apply Finset.sum_eq_zero
  intro I hI
  rw [ite_eq_right (by omega : ¬(Stable j (I.card + 1) ∧ 2 ≤ 2 * j + I.card ∧ 2 * j + I.card ≤ L - 1))]

lemma recursiveSeparatingWeightedLow_finite_prefix_of_genus
    (P : PsiTheory) (g t L : ℕ) (d : List ℕ) (hL : 1 ≤ L) (hg : L + 1 < g)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    recursiveSeparatingWeightedLow P g t L d Y =
      ∑ l ∈ Finset.range (deficit g (t :: d) + 1), weight Y l * recursiveSeparatingLow P g (t + l) L d Y := by
  let N := Finset.range (deficit g (t :: d) + 1)
  let Q : ℕ → ℕ → Finset ℕ → ℝ := fun l j I =>
    if Stable j (I.card + 1) ∧ 2 ≤ 2 * j + I.card ∧ 2 * j + I.card ≤ L - 1 then weight Y l * separatingAtomValue P g t d Y j I l else 0
  have hcut : recursiveSeparatingWeightedLow P g t L d Y =
      ∑ j ∈ Finset.range L, ∑ I ∈ (Finset.range d.length).powerset, ∑ l ∈ N, Q l j I := by
    unfold recursiveSeparatingWeightedLow
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro I hI
    have hIs := Finset.mem_powerset.mp hI
    have hcard : I.card < d.length + 1 := by
      have ht := Finset.card_le_card hIs
      simp only [Finset.card_range] at ht
      omega
    split_ifs with hguard
    · obtain ⟨hjg, hlarge⟩ := low_loss_split_child_valid_of_genus g (d.length + 1) j I.card L hg (by omega) hcard
      simpa only [Q, ite_eq_left hguard] using (separating_atom_value_hasSum P g t j d I hIs hjg hguard.1 hlarge Y).tsum_eq
    · simp only [Q, ite_eq_right hguard, Finset.sum_const_zero]
  have hpoint (l : ℕ) : (∑ j ∈ Finset.range L, ∑ I ∈ (Finset.range d.length).powerset, Q l j I) =
      weight Y l * recursiveSeparatingLow P g (t + l) L d Y := by
    rw [recursiveSeparatingLow_eq_atoms_of_genus P g t l L d hL hg Y hY]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro I hI
    dsimp [Q]
    split_ifs <;> simp only [mul_zero]
  rw [hcut]
  calc
    _ = ∑ j ∈ Finset.range L, ∑ l ∈ N, ∑ I ∈ (Finset.range d.length).powerset, Q l j I := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = ∑ l ∈ N, ∑ j ∈ Finset.range L, ∑ I ∈ (Finset.range d.length).powerset, Q l j I := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun l hl => hpoint l)

lemma recursiveSeparating_full_source_prefix_of_genus
    (P : PsiTheory) (g t L : ℕ) (d : List ℕ) (hL : 2 ≤ L) (hg : L + 1 < g)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    (∑ l ∈ Finset.range (deficit g (t :: d) + 1), weight Y l *
      ((1 / 2 : ℝ) * (∑ u ∈ Finset.range (t + l - 1), ∑ j ∈ Finset.range (g + 1),
        ∑ I ∈ (Finset.range d.length).powerset, secondSeparatingTerm P g (t + l) d u j I Y))) =
      recursiveSeparatingWeightedLow P g t L d Y +
        ∑' l : ℕ, weight Y l * (recursiveSeparatingTail P g (t + l) L d Y / 2) := by
  rw [recursiveSeparatingWeightedLow_finite_prefix_of_genus P g t L d (by omega) hg Y hY,
    (recursiveSeparatingTail_weighted_prefix_hasSum P g t L d hL Y hY).tsum_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  rw [recursiveSeparating_orientation_decomposition P g (t + l) L d (by omega) Y]
  ring

#print axioms linear_weight_parent_genus_large
#print axioms recursiveSeparatingWeightedLow_remainder_identity_of_genus
#print axioms recursiveSeparatingLow_eq_atoms_of_genus
#print axioms recursiveSeparatingWeightedLow_finite_prefix_of_genus
#print axioms recursiveSeparating_full_source_prefix_of_genus
end WP.HigherOrder.V5
