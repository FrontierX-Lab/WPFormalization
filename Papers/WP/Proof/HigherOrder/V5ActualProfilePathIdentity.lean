import Papers.WP.Proof.HigherOrder.V5ActualSeparatingFullSource
import Papers.WP.Proof.HigherOrder.RecursiveAdjacentSource
import Papers.WP.Proof.HigherOrder.AdjacentTruncation

/-! Exact source identification before estimates. Valid actual profiles
have the original full finite separating half-source, with no square window. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_adjacent_full_finite_source (P : PsiTheory) (g k : ℕ) (d : List ℕ)
    (hg : 2 ≤ g) (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀)
    (hd : (k :: d).sum ≤ dimension g (d.length + 1)) :
    profile P g (k :: d) Y - profile P g ((k + 1) :: d) Y =
      recursiveMerger P g k d Y + recursiveHandle P g k d Y +
        (∑ l ∈ Finset.range (deficit g (k :: d) + 1), weight Y l *
          ((1 / 2 : ℝ) * (∑ u ∈ Finset.range (k + l - 1), ∑ j ∈ Finset.range (g + 1),
            ∑ I ∈ (Finset.range d.length).powerset, secondSeparatingTerm P g (k + l) d u j I Y))) := by
  rw [profile_adjacent_degree_difference P g k d (by omega) Y hY (by unfold complexity; omega) hd]
  simp_rw [normalizedChildren_scaled_recursive_layer P g k _ d hg Y hY, mul_add, Finset.sum_add_distrib]
  rw [recursiveMerger_finite_prefix P g k d hg Y, recursiveHandle_finite_prefix P g k d hg Y]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro l hl
    ring
  · apply Finset.sum_congr rfl
    intro l hl
    ring

lemma actual_profile_remainder_three_sources (P : PsiTheory) (g L : ℕ) (d : List ℕ)
    (hg : 2 ≤ g) (hL : 1 ≤ L) (hd : 1 ≤ d.length) (hs : Stable g d.length)
    (hdegree : d.sum ≤ dimension g d.length) (Y z : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) :
    profile P g d Y - truncationValue (formalProfile P Y d) L z =
      -(mergerCoordinatePathResidual P g d Y L z + handleCoordinatePathResidual P g d Y L z +
        separatingCoordinatePathResidual P g d Y L z) := by
  rw [actual_profile_remainder_path P g L hL d hd hs Y z hY]
  unfold mergerCoordinatePathResidual handleCoordinatePathResidual separatingCoordinatePathResidual
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  let v := beforeCoordinate d i t
  let tail := v.eraseIdx i
  have hi' : i < d.length := Finset.mem_range.mp hi
  have hiV : i < v.length := by simpa only [v, beforeCoordinate_length] using hi'
  have hself : v[i]! = t := beforeCoordinate_self d i t hi'
  have hperm : (t :: tail).Perm v := by
    have he : t = v[i] := by rw [← hself]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hiV, Option.getD_some]
    simpa only [he] using List.getElem_cons_eraseIdx_perm hiV
  have hraise : (raiseDegree v i).Perm ((t + 1) :: tail) := by
    simpa only [raiseDegree, hself] using (List.set_perm_cons_eraseIdx hiV (t + 1))
  have hlen : tail.length + 1 = d.length := by
    have he := hperm.length_eq
    simpa only [List.length_cons, v, beforeCoordinate_length] using he
  have hsum : (t :: tail).sum ≤ dimension g (tail.length + 1) := by
    rw [hperm.sum_eq, hlen]
    exact (beforeCoordinate_sum_le d i t hi' (Finset.mem_range.mp ht).le).trans hdegree
  have hsource := actual_adjacent_full_finite_source P g t tail hg Y hY hsum
  rw [← raiseDegree_beforeCoordinate d i t hi']
  rw [canonicalAdjacentTruncation_eq_operators P Y L hL i v, profile_perm P g hraise Y, ← profile_perm P g hperm Y]
  simp only [hself, truncationValue_add]
  unfold mergerOperatorResidual handleOperatorResidual separatingFiniteOperatorResidual
  dsimp only [v, tail] at *
  simp only [hself]
  linarith only [hsource]

#print axioms actual_adjacent_full_finite_source
#print axioms actual_profile_remainder_three_sources
end WP.HigherOrder.V5
