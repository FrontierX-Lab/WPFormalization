import Papers.WP.Proof.Tight.JointCuspEstimate

/-! A geometric lower bound at the first possible exceptional coefficient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.GenuineChildCut.CuspBarrier

open Set Function MeasureTheory External
open scoped ENNReal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments PositiveConvolution BoundaryConvolution WP.TightMoments.StringFlow
open CuspDefect CuspGluing SingletonObstruction Finset

variable {g p k : ℕ}

theorem integrate (m : ℝ) (hm : 0 ≤ m) (u f : ℝ → ℝ)
    (hc : Continuous f) (hn : ∀ t ∈ Ioc 0 m, 0 ≤ u t) (he : Set.EqOn u f (Ioc 0 m)) :
    (∫⁻ x : PositiveLengths 1, ENNReal.ofReal ((Iic m).indicator u (x.val 0))
      ∂positiveLengthMeasure) = ENNReal.ofReal (∫ t in 0..m, f t) := by
  have hf : 0 ≤ᵐ[MeasureTheory.volume.restrict (Ioc 0 m)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hn t ht).trans_eq (he ht)
  rw [intervalIntegral.integral_of_le hm,
    ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc hf]
  let U := {x : Fin 1 → ℝ | ∀ j, 0 < x j}
  have hu : U = {x : Fin 1 → ℝ | 0 < x 0} := by
    ext x
    exact ⟨fun h => h 0, fun h j => by rw [Subsingleton.elim j 0]; exact h⟩
  have hU : MeasurableSet U := by
    rw [hu]
    exact measurableSet_lt measurable_const (measurable_pi_apply 0)
  let T := fun x : Fin 1 → ℝ => ENNReal.ofReal ((Iic m).indicator u (x 0))
  calc
    _ = ∫⁻ x in U, T x := lintegral_subtype_comap hU T
    _ = ∫⁻ x, U.indicator T x := (lintegral_indicator hU T).symm
    _ = ∫⁻ t, (Ioc 0 m).indicator (fun t => ENNReal.ofReal (f t)) t := by
      rw [MeasurePreserving.lintegral_map_equiv _ _
        (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm]
      apply lintegral_congr
      intro t
      rw [hu]
      change (Set.Ioi 0).indicator (fun t => ENNReal.ofReal ((Iic m).indicator u t)) t = _
      by_cases h : 0 < t
      · by_cases r : t ≤ m
        · simp [h, r, he (show t ∈ Ioc 0 m from ⟨h, r⟩)]
        · simp [h, r]
      · simp [h]
    _ = _ := lintegral_indicator measurableSet_Ioc _

theorem continuous (P : PsiTheory) (g k : ℕ) (L : Fin p → ℝ) (i : Fin p) :
    Continuous fun t => physical P g k (Function.update L i t) := by
  simp_rw [physical, jet_egf_box P g k 0 _ le_rfl, monomial_replace, powerWeight]
  fun_prop

theorem cell (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (i : Fin p) (J : Finset (Fin k)) (hj : AtOrder 0 3 J.card)
    (ho : AtOrder g p (k - J.card)) :
    CuspCells.volume hs k L (i, J) ≤ volumeModel jointTheory 0 (J.card + 3) *
      ∫ t in 0..L i, t * physical jointTheory g (k - J.card) (Function.update L i t) := by
  let f := fun t => volumeModel jointTheory 0 (J.card + 3) *
    (t * physical jointTheory g (k - J.card) (Function.update L i t))
  have hc : Continuous f := continuous_const.mul (continuous_id.mul
    (continuous jointTheory g _ L i))
  have hn (t : ℝ) (ht : t ∈ Ioc 0 (L i)) : 0 ≤ CuspKernel.term g i J L t := by
    exact mul_nonneg (mul_nonneg ht.1.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have he : Set.EqOn (CuspKernel.term g i J L) f (Ioc 0 (L i)) := by
    intro t ht
    unfold CuspKernel.term f
    rw [sphere_volume _ hj _ (sphere_nonneg (hL i) ht.1.le), ho hs _
      (replace_nonneg L hL i t ht.1.le)]
    ring
  have hp := CuspEstimate.mass hs i J L hL
  rw [integrate _ (hL i) _ f hc hn he] at hp
  rw [← intervalIntegral.integral_const_mul]
  have hpos : 0 ≤ ∫ t in 0..L i, f t := by
    rw [intervalIntegral.integral_of_le (hL i)]
    exact setIntegral_nonneg measurableSet_Ioc (fun t ht => (hn t ht).trans_eq (he ht))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq (ENNReal.toReal_ofReal hpos)

theorem loss (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hj : ∀ j ≤ k, AtOrder 0 3 j) (ho : ∀ m ≤ k, AtOrder g p m) :
    defect g (p + (k + 1)) (Fin.append L (fun _ : Fin (k + 1) => 0)) p ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * volumeModel jointTheory 0 (j + 3) *
        (∑ i, ∫ t in 0..L i, t * physical jointTheory g (k - j) (Function.update L i t)) := by
  rw [CuspCells.split_mass hs k L hL]
  let f := fun (i : Fin p) (j : ℕ) => volumeModel jointTheory 0 (j + 3) *
    ∫ t in 0..L i, t * physical jointTheory g (k - j) (Function.update L i t)
  calc
    _ ≤ ∑ i, ∑ J : Finset (Fin k), f i J.card := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro J _
      exact cell hs L hL i J (hj _ (by simpa using card_le_univ J)) (ho _ (Nat.sub_le k _))
    _ = _ := by
      simp_rw [by_card]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      exact (mul_assoc _ _ _).symm

theorem lower (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hj : ∀ j ≤ k, AtOrder 0 3 j) (ho : ∀ m ≤ k, AtOrder g p m)
    (ha : AtOrder g (p + 1) k) :
    physical jointTheory g (k + 1) L ≤ tightVolume jointTightRegions g p (k + 1) L
      (fun _ => 0) := by
  rw [eq_sub_of_add_eq (tight_step hs L hL k), physical_succ jointTheory g k hs,
    physical_suffix, ha (by unfold Stable at *; omega) _ (append_nonneg L hL 1)]
  exact sub_le_sub_left (loss hs L hL hj ho) _

theorem initial (g p : ℕ) (m : ℕ) (hm : m ≤ 1) : AtOrder g p m := by
  intro hs L hL
  interval_cases m
  · exact none_volume hs L hL
  · exact one_volume hs L hL

theorem two (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    physical jointTheory g 2 L ≤ tightVolume jointTightRegions g p 2 L (fun _ => 0) :=
  lower (k := 1) hs L hL (initial 0 3) (initial g p) (initial g (p + 1) 1 le_rfl)

end WP.V5.GenuineChildCut.CuspBarrier
end
