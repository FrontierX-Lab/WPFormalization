import Papers.WP.Proof.Local.ActualAnnularSimpleMean.LengthKernel
import Papers.WP.Proof.Local.AnnularSecondMoment.Catalogue
import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.MI
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

/-! The two annular roots of Proposition W.4(ii) are evaluated on the genuine
original WP windows. The ordered graph complement includes every cut outside
the two-planar-cap star. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.AnnularVariance
open WP.External WP.External.HyperbolicPacking WP.RandomGeometry WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.AnnularBorel WP.V5.Local.TupleIntegral
open WP.V5.AnnularMean WP.V5.RawFibre WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.SimplePairs WP.V5.Stage1.AnnularBound
open WP.V5.Stage1.CyclicModels

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n : ℕ} (hs : WP.Stable g n)

/-- The complement of the actual ordered two-cap star in the cut descriptor. -/
def NonleadingWaistPair (g : ℕ) {n : ℕ} (D : MulticurveCutData n 2) : Prop :=
  ¬ ∃ k : Fin 2 → ℕ, ∃ f : PlanarLabelBlocks n 2 k,
    Nonempty (MulticurveCutData.Isomorphism (generalPlanarStarCut g n 2 k f) D)

private theorem nonleadingWaistPair_isomorphism {g n : ℕ} {D E : MulticurveCutData n 2}
    (e : D.Isomorphism E) : NonleadingWaistPair g D ↔ NonleadingWaistPair g E := by
  constructor
  · rintro h ⟨k,f,⟨a⟩⟩
    exact h ⟨k,f,⟨a.trans e.symm⟩⟩
  · rintro h ⟨k,f,⟨a⟩⟩
    exact h ⟨k,f,⟨a.trans e⟩⟩

/-- Both lengths and the nonleading cut come from the same original
surface. The ordered pair counts each simple unoriented waist once in
each coordinate and assigns no multiplicity to descriptor witnesses. -/
def originalNonleadingWaistPairSum (L : ℝ) (q : (Fin 2 → ℝ) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ σ : Window (A.model g n X) 2 L,
    if NonleadingWaistPair g (descriptor (A.model g n X) (hc g n X)
      (chosenWPLift W0 g n hs X) (sourceCuspEquivAtWPLift W0 g n hs X) σ)
    then q (fun i => (A.model g n X).curves.length (σ.val i)) else 0

include MI S0 in
/-- The actual nonleading ordered annular sum obeys the original WP law
for every nonnegative Borel length test on that same pair of curves. -/
theorem original_nonleading_waist_pair_nn_mean
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (L : ℝ) (q : (Fin 2 → ℝ) → ℝ≥0∞) (hq : Measurable q) :
    Measurable (originalNonleadingWaistPairSum A hc W0 hs L q) ∧
      (∫⁻ X, originalNonleadingWaistPairSum A hc W0 hs L q X ∂wpProbability G g n) =
        ∫⁻ X, WP.V5.Stage1.OtherDisjointPairs.weightedSum H T X L q ∂wpProbability G g n := by
  let β := sourceCuspEquiv W0 g n hs
  let O := WP.V5.Stage1.OtherDisjointPairs.Orbit T g n
  let b (o : O) := trueShapeLengthSum A hc β (T.cut o.val) L q
  have hLaw (o : O) := actual_shape_length_weighted_integral A hc T MI W0 S0 β hs
    (sourceCuspEquiv_labels W0 g n hs) h11 h20 o.val L q hq
  have hPartition (X : G.Moduli g n (fun _ => 0)) :
      originalNonleadingWaistPairSum A hc W0 hs L q X = ∑ o : O, b o X := by
    unfold originalNonleadingWaistPairSum b trueShapeLengthSum
    simp only [tsum_fintype]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    let D := descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface) (β X) σ
    change (if NonleadingWaistPair g D then q (fun i => (A.model g n X).curves.length (σ.val i)) else 0) = _
    obtain ⟨o,⟨e⟩,hUnique⟩ := exists_unique_catalogue A T hc X (β X) σ
    by_cases h : NonleadingWaistPair g D
    · let o' : O := ⟨o,(nonleadingWaistPair_isomorphism e).mp h⟩
      rw [ite_eq_left h,Finset.sum_eq_single o']
      · exact (ite_eq_left ⟨e⟩).symm
      · intro p _ hp
        apply ite_eq_right
        exact fun hp' => hp (Subtype.ext (hUnique p.val hp'))
      · simp
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro p _
      apply ite_eq_right
      rintro ⟨ep⟩
      exact h ((nonleadingWaistPair_isomorphism ep).mpr p.property)
  have hLength (o : O) (X : G.Moduli g n (fun _ => 0)) :
      T.orbitSum o.val (fun x => cutLengthTest 2 L x * q x) X =
        T.orbitSum o.val (pairLengthTest L q) X := by
    unfold MulticurveTopology.orbitSum
    apply tsum_congr
    intro γ
    let x := fun i : Fin 2 => H.length (γ.val i)
    have hx : x ∈ cutLengthBox 2 L ↔ ∀ i, x i ≤ L :=
      ⟨fun h => h.2,fun h => ⟨fun i => (H.length_pos (γ.val i)).le,h⟩⟩
    change cutLengthTest 2 L x * q x = pairLengthTest L q x
    by_cases h : ∀ i, x i ≤ L
    · rw [cutLengthTest,indicator_of_mem (hx.mpr h),one_mul,pairLengthTest,ite_eq_left h]
    · rw [cutLengthTest,indicator_of_notMem (fun hh => h (hx.mp hh)),zero_mul,pairLengthTest,ite_eq_right h]
  rw [show originalNonleadingWaistPairSum A hc W0 hs L q =
    (fun X => ∑ o : O, b o X) from funext hPartition]
  refine ⟨Finset.measurable_sum _ (fun o _ => (hLaw o).1),?_⟩
  simp_rw [WP.V5.Stage1.OtherDisjointPairs.weightedSum_eq_orbitSum]
  simp only [wpProbability,lintegral_smul_measure]
  congr 1
  rw [lintegral_finsetSum _ (fun o _ => (hLaw o).1),
    lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val _ (pairLengthTest_measurable L q hq))]
  apply Finset.sum_congr rfl
  intro o _
  exact (hLaw o).2.trans (lintegral_congr (hLength o))

include MI S0 in
/-- The genuine annular-annular nonleading part of W.4(ii). The linear
bound is uniform over Borel length weights, including the original
absolute rooted cyclic kernel products. -/
theorem original_nonleading_waist_pair_linear_bound
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ (B : ℝ) (_hB : 0 ≤ B)
        (q : (Fin 2 → ℝ) → ℝ≥0∞) (_hq : Measurable q),
        (∀ x, q x ≤ ENNReal.ofReal B) →
        Measurable (originalNonleadingWaistPairSum A hc W0 (hst m) L q) ∧
        (∫⁻ X, originalNonleadingWaistPairSum A hc W0 (hst m) L q X
          ∂wpProbability G (gs m) (ns m)) ≤ ENNReal.ofReal (C * B * (gs m : ℝ)) := by
  obtain ⟨C,hC,hBound⟩ := WP.V5.Stage1.OtherDisjointPairs.count_lintegral_linear_bound
    H T MI gs ns hg lam hlam hd L hL
  refine ⟨C,hC,?_⟩
  filter_upwards [hg.eventually_ge_atTop 3,hBound] with m hm hb
  intro B hB q hq hqB
  have h11 : (gs m,ns m) ≠ (1,1) := fun h => by have he := (Prod.mk.inj h).1; omega
  have h20 : (gs m,ns m) ≠ (2,0) := fun h => by have he := (Prod.mk.inj h).1; omega
  have h := original_nonleading_waist_pair_nn_mean A hc T MI W0 S0 (hst m) h11 h20 L q hq
  have hcLaw := original_nonleading_waist_pair_nn_mean A hc T MI W0 S0 (hst m)
    h11 h20 L (fun _ => 1) measurable_const
  refine ⟨h.1,?_⟩
  calc
    _ ≤ ∫⁻ X, ENNReal.ofReal B * originalNonleadingWaistPairSum A hc W0 (hst m) L (fun _ => 1) X
        ∂wpProbability G (gs m) (ns m) := by
      apply lintegral_mono
      intro X
      unfold originalNonleadingWaistPairSum
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro σ _
      split_ifs
      · simpa only [mul_one] using hqB _
      · rw [mul_zero]
    _ = ENNReal.ofReal B * ∫⁻ X, WP.V5.Stage1.OtherDisjointPairs.countWindow H T X L
        ∂wpProbability G (gs m) (ns m) := by
      rw [lintegral_const_mul _ hcLaw.1,hcLaw.2]
      simp only [WP.V5.Stage1.OtherDisjointPairs.count_NN,WP.V5.Stage1.OtherDisjointPairs.countWindow_eq_count]
    _ ≤ _ := by
      rw [mul_comm C B,mul_assoc,ENNReal.ofReal_mul hB]
      exact mul_le_mul' le_rfl hb

include MI S0 in
/-- The W.4(ii) bound with the two genuine annular cyclic fibres inserted.
Their displacement windows and test norms are independent. -/
theorem original_nonleading_annular_pair_rooted_fibre_bound
    (gs ns : ℕ → ℕ) (hst : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R S : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop,
      ∀ (j k : ℕ), 0 < j → 0 < k → ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k)
      (K J : ℝ), 0 ≤ K → 0 ≤ J →
      (∀ a, |f.val a| ≤ K) → (∀ a, |q.val a| ≤ J) →
      let weight (x : Fin 2 → ℝ) :=
        ENNReal.ofReal ((Iic R).indicator (fun L => |annularWeight R j f.val L|) (x 0) *
          (Iic S).indicator (fun L => |annularWeight S k q.val L|) (x 1))
      Measurable (originalNonleadingWaistPairSum A hc W0 (hst m) (max R S) weight) ∧
        (∫⁻ X, originalNonleadingWaistPairSum A hc W0 (hst m) (max R S) weight X
          ∂wpProbability G (gs m) (ns m)) ≤ ENNReal.ofReal (C * K * J * (gs m : ℝ)) := by
  obtain ⟨C,hC,hRate⟩ := original_nonleading_waist_pair_linear_bound A hc T MI W0 S0
    gs ns hst hg lam hlam hd (max R S) (hR.trans (le_max_left _ _))
  obtain ⟨a,ha,hA⟩ := actual_annular_weight_uniform_bound R
  obtain ⟨b,hb,hB⟩ := actual_annular_weight_uniform_bound S
  refine ⟨C*a*b,by positivity,?_⟩
  filter_upwards [hRate] with m hm
  intro j k hj hk f q K J hK hJ hf hq
  let u := (Iic R).indicator (fun L => |annularWeight R j f.val L|)
  let v := (Iic S).indicator (fun L => |annularWeight S k q.val L|)
  have hU : Measurable u :=
    (measurable_annularWeight R j hj f.val f.property.1 K hf).abs.indicator measurableSet_Iic
  have hV : Measurable v :=
    (measurable_annularWeight S k hk q.val q.property.1 J hq).abs.indicator measurableSet_Iic
  have hW : Measurable (fun x : Fin 2 → ℝ => ENNReal.ofReal (u (x 0) * v (x 1))) :=
    ((hU.comp (measurable_pi_apply 0)).mul (hV.comp (measurable_pi_apply 1))).ennreal_ofReal
  have hu (L : ℝ) : u L ≤ a*K := by
    by_cases h : L ∈ Iic R
    · rw [show u L = |annularWeight R j f.val L| from indicator_of_mem h _]
      simpa only [max_eq_left hK] using hA j hj f.val f.property.1 K hf L
    · rw [show u L = 0 from indicator_of_notMem h _]
      positivity
  have hv (L : ℝ) : v L ≤ b*J := by
    by_cases h : L ∈ Iic S
    · rw [show v L = |annularWeight S k q.val L| from indicator_of_mem h _]
      simpa only [max_eq_left hJ] using hB k hk q.val q.property.1 J hq L
    · rw [show v L = 0 from indicator_of_notMem h _]
      positivity
  have hw (x : Fin 2 → ℝ) : ENNReal.ofReal (u (x 0) * v (x 1)) ≤ ENNReal.ofReal ((a*K)*(b*J)) := by
    apply ENNReal.ofReal_le_ofReal
    have hv₀ : 0 ≤ v (x 1) := by
      unfold v Set.indicator
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    exact mul_le_mul (hu _) (hv _) hv₀ (by positivity)
  have h := hm ((a*K)*(b*J)) (by positivity) _ hW hw
  have he : C * ((a*K)*(b*J)) * (gs m : ℝ) = C*a*b*K*J*(gs m : ℝ) := by ring
  simpa only [he,u,v] using h

end WP.V5.Local.AnnularVariance
