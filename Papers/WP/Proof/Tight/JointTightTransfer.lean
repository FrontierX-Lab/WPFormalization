import Papers.WP.Proof.Tight.JointTightLabelledCuts

/-! Uniform coefficient transfer for ordinary labelled cuts with tight child weights.
Both saddle and small-weight choices give a bound at the common density scale. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightTransfer

open Set Filter Finset MeasureTheory External TightMoments
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.Critical WP.Critical.CutGraphOrbits TightSeparating TightSeparating.RawCuts
open TightConnected TightLabelledCuts
open scoped _root_.Topology

variable (P : PsiTheory) {g n k Q : ℕ}

def Transfer (g n : ℕ) (s K : ℝ) : Prop :=
  tightParameterScale (inverseY s) ≤ 2 * tightScale ((n : ℝ) / (g : ℝ)) ∧
  ∀ Q : ℕ, ∀ a p : Fin Q → ℕ,
    (∀ i, 1 ≤ p i) → (∀ i, Stable (a i) (p i)) →
    (∑ i, complexity (a i) (p i)) = complexity g 0 →
    ∀ L : (i : Fin Q) → Fin (p i) → ℝ,
      realCoeff (cutProductG P a p L) n / realCoeff (Phi P g) n ≤
        K * ((cutProductG P a p L s).re / markedF P g 0 s)

theorem large :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n ≥ N,
      ∃ s ∈ Ioo (0 : ℝ) xCritical, Transfer P g n s K := by
  obtain ⟨K, hK, h⟩ := separating_coefficient_transfer_unbounded P
  refine ⟨K, hK, ?_⟩
  by_contra! hn
  choose gg hg nn hn hbad using fun j : ℕ => hn (j + 2)
  have hg2 : ∀ j, 2 ≤ gg j := fun j => by have := hg j; omega
  have hn2 : ∀ j, 2 ≤ nn j := fun j => by have := hn j; omega
  have hgg : Tendsto gg atTop atTop :=
    tendsto_atTop_mono (fun j => by have := hg j; exact le_trans (Nat.le_add_right j 2) this)
      tendsto_id
  have hnn : Tendsto nn atTop atTop :=
    tendsto_atTop_mono (fun j => by have := hn j; exact le_trans (Nat.le_add_right j 2) this)
      tendsto_id
  obtain ⟨j, hj, hs⟩ := ((h gg nn hgg hnn hg2 hn2).and
    ((tight_connected_original_scale gg nn hgg hnn).eventually
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists
  exact hbad j _ (connectedSaddle_spec _ _ (hg2 j) (hn2 j)).1
    ⟨(div_le_iff₀ (tightScale_pos _ (by positivity))).mp hs.le, hj⟩

theorem small (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n < M,
      ∃ s ∈ Ioo (0 : ℝ) xCritical, ∃ K ∈ Ioc (0 : ℝ) C, Transfer P g n s K := by
  induction M with
  | zero => exact ⟨1, one_pos, 0, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ M ih =>
    obtain ⟨C, hC, N, hi⟩ := ih
    obtain ⟨K, hK, h⟩ := separating_coefficient_transfer_bounded P M 1 one_pos
    have ht := Analysis.complexity_real_tendsto_atTop 0
    obtain ⟨N', hN⟩ := eventually_atTop.1
      (((ht.eventually_gt_atTop 0).and (connected_small_weight_eventually _ ht 1 zero_le_one)).and
        ((h id tendsto_id).and ((tight_connected_original_bounded_scale id tendsto_id M 1
          one_pos).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))))
    refine ⟨max C K, lt_max_of_lt_left hC, max N N', ?_⟩
    intro g hg n hn
    rcases Nat.lt_succ_iff.mp hn |>.eq_or_lt with rfl | hn
    · obtain ⟨⟨hpos, hx⟩, hT, hS⟩ := hN g (le_of_max_le_right hg)
      exact ⟨_, ⟨div_pos one_pos hpos, hx.2⟩, K, ⟨hK, le_max_right _ _⟩,
        (div_le_iff₀ (tightScale_pos _ (by positivity))).mp hS.le,
        fun Q a p hp hs _ => hT Q a p hp hs⟩
    · obtain ⟨s, hs, k, hk, ht⟩ := hi g (le_of_max_le_left hg) n hn
      exact ⟨s, hs, k, ⟨hk.1, hk.2.trans (le_max_left _ _)⟩, ht⟩

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      ∃ s ∈ Ioo (0 : ℝ) xCritical, ∃ K ∈ Ioc (0 : ℝ) C, Transfer P g n s K := by
  obtain ⟨K, hK, M, hu⟩ := large P
  obtain ⟨C, hC, N, hb⟩ := small P M
  refine ⟨max C K, lt_max_of_lt_left hC, max N M, ?_⟩
  intro g hg n
  rcases lt_or_ge n M with hn | hn
  · obtain ⟨s, hs, k, hk, ht⟩ := hb g (le_of_max_le_left hg) n hn
    exact ⟨s, hs, k, ⟨hk.1, hk.2.trans (le_max_left _ _)⟩, ht⟩
  · obtain ⟨s, hs, ht⟩ := hu g (le_of_max_le_right hg) n hn
    exact ⟨s, hs, K, ⟨hK, le_max_right _ _⟩, ht⟩

theorem ratio (S : CutSkeleton k Q) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (a : Fin Q → ℕ) (hp : ∀ i, 1 ≤ S.degree i) (hs : ∀ i, Stable (a i) (S.degree i))
    (hg : 2 ≤ g) (he : (∑ i, a i) + k + 1 = g + Q) (n : ℕ) :
    (∑ b : Fin n → Fin Q, weightAt S x (a, b)) / volumeModel jointTheory g n =
      (realCoeff (cutProductG jointTheory a S.degree (lengths S.emptyCuspData x)) n /
        realCoeff (Phi jointTheory g) n) / (2 * Real.pi ^ 2) ^ k := by
  let D := S.cutData a (Fin.elim0 : Fin 0 → Fin Q)
  have hs' : ∀ i, Stable (D.genus i) (D.boundaryCount i) := by
    change ∀ i : Fin Q, Stable (a i) (D.boundaryCount i)
    rw [show D.boundaryCount = S.degree from empty_boundary S a]
    exact hs
  have hd := tight_cut_dimension_budget g k D hs' he hg
  rw [show D.boundaryCount = S.degree from empty_boundary S a] at hd
  change (∑ i : Fin Q, dimension (a i) (S.degree i)) + k = dimension g 0 at hd
  have hdim : dimension g n = (∑ i, dimension (a i) (S.degree i)) + n + k := by
    unfold dimension at *
    omega
  rw [labelled S x hx a hp hs, unmarked_realCoeff_volume, hdim, pow_add _ _ k,
    div_div_eq_mul_div]
  apply (eq_div_iff (by positivity)).mpr
  ring

end WP.V5.GenuineChildCut.TightTransfer
end
