import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthMean
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthLimit

/-! Aggregation of the actual ordered path classes over all feasible
inherited cusp allocations at the Q.3 cutoffs. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointCuts

open WP.External WP.Critical WP.V5.DenseGeometry WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

private def qAncestryValid {s : ℕ} (a : Fin s → Fin (n + 1)) (c : Fin (n + 1)) : Prop :=
  (∀ j, 1 ≤ (a j).val) ∧ 2 ≤ c.val ∧ (∑ j, (a j).val) + c.val ≤ n

private instance {s : ℕ} (a : Fin s → Fin (n + 1)) (c : Fin (n + 1)) :
    Decidable (qAncestryValid a c) := by unfold qAncestryValid; infer_instance

/-- All original ordered path orbit classes of the given rank, summed
over feasible inherited cusp allocations. -/
def qAncestryAllStatistic (s : ℕ) (δ : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ a : Fin s → Fin (n + 1), ∑ c : Fin (n + 1),
    if qAncestryValid a c then qAncestryPathStatistic T (fun j => (a j).val) c.val δ X else 0

private theorem qAncestrySummand_measurable (MI : MirzakhaniIntegration G H T)
    {s : ℕ} (δ : ℝ) (a : Fin s → Fin (n + 1)) (c : Fin (n + 1)) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      if qAncestryValid a c then qAncestryPathStatistic T (fun j => (a j).val) c.val δ X
      else 0) := by
  split_ifs
  · unfold qAncestryPathStatistic
    exact subsetStatistic_measurable T _ _ _ _ MI _ (pantsWindowTest_measurable _ (fun _ =>
      measurableSet_Icc))
  · exact measurable_const

/-- An actual observed ordered path class can be excluded using the Borel
event that its summed statistic is at least one. -/
def qAncestryClassEvent (g n s : ℕ) (δ : ℝ) : Set (G.Moduli g n (fun _ => 0)) :=
  {X | 1 ≤ qAncestryAllStatistic T s δ X}

theorem qAncestryClassEvent_measurable (MI : MirzakhaniIntegration G H T) (g n s : ℕ) (δ : ℝ) :
    MeasurableSet (qAncestryClassEvent T g n s δ) := by
  apply measurableSet_le measurable_const
  unfold qAncestryAllStatistic
  exact Finset.measurable_sum _ (fun a _ =>
    Finset.measurable_sum _ (fun c _ => qAncestrySummand_measurable T MI δ a c))

private def qAncestryNumericalSummand (P : PsiTheory) (g : ℕ) {s : ℕ} (δ : ℝ)
    (a : Fin s → Fin (n + 1)) (c : Fin (n + 1)) : ℝ :=
  if qAncestryValid a c then
    (δ ^ 2 * Real.exp δ / (2 * physicalP)) ^ (s + 1) *
      ((n : ℝ) * (∏ j, realCoeff (iteratedDeriv 2 (Phi P 0)) (a j).val) *
        realCoeff (iteratedDeriv 1 (Phi P 0)) c.val *
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n - ((∑ j, (a j).val) + c.val)) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)))
  else 0

private theorem qAncestryNumericalSummand_nonneg (P : PsiTheory) (g : ℕ) {s : ℕ} (δ : ℝ)
    (a : Fin s → Fin (n + 1)) (c : Fin (n + 1)) :
    0 ≤ qAncestryNumericalSummand P g δ a c := by
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have coeff (h r j : ℕ) (hr : 1 ≤ r) : 0 ≤ realCoeff (iteratedDeriv r (Phi P h)) j :=
    (EvaluationBridge.marked_coefficients P h r hr j).1
  unfold qAncestryNumericalSummand
  split_ifs
  · exact mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg (fun _ _ => coeff 0 2 _ (by omega)))) (coeff 0 1 _ (by omega)))
        (div_nonneg (coeff g 1 _ (by omega)) (coeff g 1 _ (by omega))))
  · exact le_rfl

/-- The actual finite sum of the ordered path class means is bounded by
the complete explicit numerical expression of Q.3. -/
theorem qAncestryAllStatistic_mean_le (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫⁻ X, qAncestryAllStatistic T s δ X ∂wpProbability G g n) ≤
      ENNReal.ofReal (qAncestryNumericalBound P g n s δ) := by
  have hNum : qAncestryNumericalBound P g n s δ =
      ∑ a : Fin s → Fin (n + 1), ∑ c : Fin (n + 1), qAncestryNumericalSummand P g δ a c := by
    unfold qAncestryNumericalBound qAncestryCoefficientSum
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    unfold qAncestryNumericalSummand qAncestryValid
    by_cases hc : (∀ j, 1 ≤ (a j).val) ∧ 2 ≤ c.val ∧ (∑ j, (a j).val) + c.val ≤ n
    · simp only [ite_eq_left hc]
      exact (ite_eq_left hc).symm
    · simp only [ite_eq_right hc, mul_zero]
      exact (ite_eq_right hc).symm
  rw [hNum, ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun c _ =>
    qAncestryNumericalSummand_nonneg P g δ a c)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => qAncestryNumericalSummand_nonneg P g δ _ c)]
  unfold qAncestryAllStatistic
  rw [lintegral_finsetSum _ (fun a _ => Finset.measurable_sum _ (fun c _ =>
    qAncestrySummand_measurable T MI δ a c))]
  apply Finset.sum_le_sum
  intro a _
  rw [lintegral_finsetSum _ (fun c _ => qAncestrySummand_measurable T MI δ a c)]
  apply Finset.sum_le_sum
  intro c _
  unfold qAncestryNumericalSummand
  by_cases hc : qAncestryValid a c
  · simp only [ite_eq_left hc]
    exact qAncestryPathStatistic_mean_le T MI hg (fun j => (a j).val) c.val hc.1 hc.2.1 hc.2.2 hδ
  · simp [hc]

/-- Every short actual length tuple in one of the indicated classes
contributes at least one to the aggregate statistic. -/
theorem actual_qAncestry_class_mem_event {s : ℕ} {δ : ℝ}
    (a : Fin s → Fin (n + 1)) (c : Fin (n + 1))
    (hA : ∀ i, 1 ≤ (a i).val) (hC : 2 ≤ c.val) (hK : (∑ i, (a i).val) + c.val ≤ n)
    (X : G.Moduli g n (fun _ => 0))
    (o : RootedOrbits T (qAncestrySkeleton s) (qAncestryPlanarVertices s)
      (fun _ => 0) (g := g) (n := n))
    (ho : o ∈ rootedClassSet T (qAncestrySkeleton s) (qAncestryPlanarVertices s)
      (fun _ => 0) (qAncestryCuspNumbers n s (fun i => (a i).val) c.val))
    (f : Fin (s + 1) → H.Primitive g n X) (hf : T.orbitMem o.val X f)
    (hδ : ∀ i, H.length (f i) ≤ δ) : X ∈ qAncestryClassEvent T g n s δ := by
  let I : Fin (s + 1) → Set ℝ := fun _ => Icc 0 δ
  have htest : pantsWindowTest I (fun i => H.length (f i)) = 1 :=
    ite_eq_left (fun i => ⟨(H.length_pos (f i)).le, hδ i⟩)
  have horbit : 1 ≤ T.orbitSum o.val (pantsWindowTest I) X := by
    rw [← htest]
    exact ENNReal.le_tsum
      (f := fun u : {u : Fin (s + 1) → H.Primitive g n X // T.orbitMem o.val X u} =>
        pantsWindowTest I (fun i => H.length (u.val i))) ⟨f, hf⟩
  have hstat : 1 ≤ qAncestryPathStatistic T (fun i => (a i).val) c.val δ X := by
    unfold qAncestryPathStatistic subsetStatistic
    exact horbit.trans (Finset.single_le_sum (f := fun b =>
      T.orbitSum b.val (pantsWindowTest I) X) (fun _ _ => zero_le) ho)
  have hvalid : qAncestryValid a c := ⟨hA, hC, hK⟩
  change 1 ≤ qAncestryAllStatistic T s δ X
  unfold qAncestryAllStatistic
  exact (hstat.trans (ite_eq_left hvalid).ge).trans
    ((Finset.single_le_sum (f := fun b => if qAncestryValid a b then
        qAncestryPathStatistic T (fun i => (a i).val) b.val δ X else 0)
      (fun _ _ => zero_le) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (f := fun b => ∑ d : Fin (n + 1), if qAncestryValid b d then
        qAncestryPathStatistic T (fun i => (b i).val) d.val δ X else 0)
      (fun _ _ => zero_le) (Finset.mem_univ a)))

/-- The ordered ancestry orbit class event has probability tending to zero
at the precise Q.3 cutoffs in the growing-density regime. -/
theorem qAncestryClassEvent_probability_tendsto_zero (MI : MirzakhaniIntegration G H T)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hdense : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      (qAncestryClassEvent T (gs i) (ns i) (qPruningDepthCutoff (ns i) C₀ - 1)
        (qPruningLength (ns i)))) atTop (𝓝 0) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (qAncestryNumericalBound_tendsto_zero P gs ns hg hn hdense C₀ hC₀)
  simp only [ENNReal.ofReal_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [hg.eventually_ge_atTop 3] with i hi
  let s := qPruningDepthCutoff (ns i) C₀ - 1
  let δ := qPruningLength (ns i)
  have hδ : 0 ≤ δ := by
    unfold δ qPruningLength
    exact inv_nonneg.mpr (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (ns i)]))
  apply le_trans _ (qAncestryAllStatistic_mean_le T MI hi s hδ)
  apply meas_le_lintegral₀ (f := qAncestryAllStatistic T s δ) _ (fun _ hx => hx)
  unfold qAncestryAllStatistic
  exact (Finset.measurable_sum _ (fun a _ =>
    Finset.measurable_sum _ (fun c _ => qAncestrySummand_measurable T MI δ a c))).aemeasurable

end WP.V5.EndpointCuts
