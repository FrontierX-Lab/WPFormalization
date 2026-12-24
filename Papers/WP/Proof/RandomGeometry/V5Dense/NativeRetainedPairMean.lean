import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreNesting
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.LengthKernel
import Papers.WP.Proof.Local.PositiveGenusCutCount.Subset
import Papers.WP.Proof.Spectral.Supercritical.LogCuspBudget.BranchEuler
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Aggregate

/-! The original nested-path length test on actual native cut windows. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators Topology
universe u v w z

namespace WP.V5.Stage1.NestedPlanarOrbits
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation WP.V5.AnnularMean
open WP.V5.Stage1.NestedPlanar WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading WP.V5.Stage1.LogCuspBudget
open WP.V5.Local.PositiveCutCount WP.V5.DenseGeometry WP.V5.EndpointWaists WP.V5.DenseScales

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
local notation "WP₀" => G.Moduli g n (fun _ => 0)
local notation "B" X:max => A.model g n X
local notation "l" X:max => chosenSourceLift (BorderedGeometry.surface (B X))

private abbrev NativeRetainedType (a b : ℕ) :=
  ↥(rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n) (cuspNumbers n a b))

/-- An arbitrary nonnegative length test for each actual oriented path
    with its own intervening and innermost original cusp count. -/
def nativePathPairStatistic (δ : ℝ) (F : ℕ → ℕ → (Fin 2 → ℝ) → ℝ≥0∞) (X : WP₀) : ℝ≥0∞ :=
  ∑ j : Fin n, ∑ k : Fin n,
    if j.val+1+(k.val+2) ≤ n then
      ∑ p : NativeRetainedType T (g:=g) (n:=n) (j.val+1) (k.val+2),
        trueShapeLengthSum A hc β (T.cut p.val.val) δ (F (j.val+1) (k.val+2)) X
    else 0

/-- The same ordered shape sum, on the supplied coherent lift of the WP point. -/
def trueShapeLengthSumAtLift
    (L : ∀ X : WP₀, SL2Lift (sourceDeck (B X).surface))
    (b : ∀ X : WP₀, Fin n ≃ ParabolicCuspClass (L X).group)
    {r : ℕ} (D : MulticurveCutData n r) (δ : ℝ)
    (F : (Fin r → ℝ) → ℝ≥0∞) (X : WP₀) : ℝ≥0∞ :=
  ∑' σ : Window (B X) r δ,
    if Nonempty ((descriptor (B X) (hc g n X) (L X) (b X) σ).Isomorphism D)
    then F (fun i => (B X).curves.length (σ.val i)) else 0

/-- The original oriented-path count on a supplied coherent lift, with
the same rooted catalogue, cusp numbering, and two physical periods. -/
def nativePathPairStatisticAtLift
    (L : ∀ X : WP₀, SL2Lift (sourceDeck (B X).surface))
    (b : ∀ X : WP₀, Fin n ≃ ParabolicCuspClass (L X).group)
    (δ : ℝ) (F : ℕ → ℕ → (Fin 2 → ℝ) → ℝ≥0∞) (X : WP₀) : ℝ≥0∞ :=
  ∑ j : Fin n, ∑ k : Fin n,
    if j.val+1+(k.val+2) ≤ n then
      ∑ p : NativeRetainedType T (g:=g) (n:=n) (j.val+1) (k.val+2),
        trueShapeLengthSumAtLift A hc L b (T.cut p.val.val) δ (F (j.val+1) (k.val+2)) X
    else 0

private def cataloguePathPairStatistic
    (F : ℕ → ℕ → (Fin 2 → ℝ) → ℝ≥0∞) (X : WP₀) : ℝ≥0∞ :=
  ∑ j : Fin n, ∑ k : Fin n,
    if j.val+1+(k.val+2) ≤ n then
      subsetStatistic T pathSkeleton planarVertices (fun _ => 0)
        (rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
          (cuspNumbers n (j.val+1) (k.val+2))) (F (j.val+1) (k.val+2)) X
    else 0

/-- The retained path count with both true original lengths in their
    respective windows, on actual native disjoint two-waist cuts. -/
def nativeRetainedPairStatistic (τ δ : ℝ) (X : WP₀) : ℝ≥0∞ :=
  nativePathPairStatistic A hc T β δ (fun a b => pantsWindowTest (retainedPairWindows τ δ a b)) X

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- Genuine native ordered paths have the same expectation as the
    numerical catalogue, for each Borel test supported on the two-cut
    box. Each cut period stays attached to its own actual boundary. -/
private theorem native_path_pair_statistic_lintegral_eq (hg : 3 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (δ : ℝ) (F : ℕ → ℕ → (Fin 2 → ℝ) → ℝ≥0∞)
    (hmF : ∀ a b, Measurable (F a b))
    (hSupp : ∀ (a b : ℕ) (x : Fin 2 → ℝ), F a b x ≠ 0 → ∀ i, x i ∈ Icc 0 δ) :
    Measurable (nativePathPairStatistic A hc T β δ F) ∧
      (∫⁻ X, nativePathPairStatistic A hc T β δ F X ∂wpProbability G g n) =
        ∫⁻ X, cataloguePathPairStatistic T F X ∂wpProbability G g n := by
  let μ := wpProbability G g n
  let hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have := congrArg Prod.snd h; omega
  let C (a b : ℕ) (p : NativeRetainedType T (g:=g) (n:=n) a b) :=
    trueShapeLengthSum A hc β (T.cut p.val.val) δ (F a b)
  let O (a b : ℕ) (p : NativeRetainedType T (g:=g) (n:=n) a b) := T.orbitSum p.val.val (F a b)
  have hmO (a b : ℕ) (p : NativeRetainedType T (g:=g) (n:=n) a b) : Measurable (O a b p) :=
    MI.orbitSum_measurable p.val.val _ (hmF a b)
  have hCut (a b : ℕ) (p : NativeRetainedType T (g:=g) (n:=n) a b) :
      Measurable (C a b p) ∧ (∫⁻ X, C a b p X ∂μ) = ∫⁻ X, O a b p X ∂μ := by
    obtain ⟨hm,hi⟩ := actual_shape_length_weighted_integral A hc T MI W₀ Slices β hs hLabels
      h11 h20 p.val.val δ (F a b) (hmF a b)
    have ht : (fun x => cutLengthTest 2 δ x * F a b x) = F a b := by
      funext x
      by_cases hx : F a b x = 0
      · simp only [hx,mul_zero]
      · rw [cutLengthTest_eq_pantsWindowTest]
        simp only [pantsWindowTest,ite_eq_left (hSupp a b x hx),one_mul]
    rw [ht] at hi
    refine ⟨hm,?_⟩
    simp only [μ,wpProbability,lintegral_smul_measure,smul_eq_mul,C,O]
    rw [hi]
  let C₂ (j k : Fin n) (X : WP₀) :=
    if j.val+1+(k.val+2) ≤ n then ∑ p, C (j.val+1) (k.val+2) p X else 0
  let S (a b : ℕ) : WP₀ → ℝ≥0∞ := subsetStatistic T pathSkeleton planarVertices (fun _ => 0)
    (rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b)) (F a b)
  let O₂ (j k : Fin n) (X : WP₀) :=
    if j.val+1+(k.val+2) ≤ n then S (j.val+1) (k.val+2) X else 0
  have hO (a b : ℕ) (X : WP₀) : S a b X =
      ∑ p : NativeRetainedType T (g:=g) (n:=n) a b, O a b p X := by
    unfold S subsetStatistic
    exact (Finset.sum_coe_sort _ (fun (p : RootedOrbits T pathSkeleton planarVertices
      (fun _ => 0) (g:=g) (n:=n)) => T.orbitSum p.val (F a b) X)).symm
  have hm₂ (j k : Fin n) : Measurable (C₂ j k) := by
    unfold C₂
    split_ifs
    · exact Finset.measurable_sum _ (fun p _ => (hCut _ _ p).1)
    · exact measurable_const
  have hm₃ (j k : Fin n) : Measurable (O₂ j k) := by
    unfold O₂
    split_ifs
    · exact subsetStatistic_measurable T _ _ _ _ MI _ (hmF _ _)
    · exact measurable_const
  have h₂ (j k : Fin n) : (∫⁻ X, C₂ j k X ∂μ) = ∫⁻ X, O₂ j k X ∂μ := by
    unfold C₂ O₂
    split_ifs
    · simp_rw [hO]
      rw [lintegral_finsetSum _ (fun p _ => (hCut _ _ p).1),
        lintegral_finsetSum _ (fun p _ => hmO _ _ p)]
      exact Finset.sum_congr rfl (fun p _ => (hCut _ _ p).2)
    · rfl
  change Measurable (fun X => ∑ j, ∑ k, C₂ j k X) ∧
    (∫⁻ X, ∑ j, ∑ k, C₂ j k X ∂μ) = ∫⁻ X, ∑ j, ∑ k, O₂ j k X ∂μ
  refine ⟨Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun k _ => hm₂ j k)),?_⟩
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun k _ => hm₂ j k)),
    lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun k _ => hm₃ j k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_finsetSum _ (fun k _ => hm₂ j k),lintegral_finsetSum _ (fun k _ => hm₃ j k)]
  exact Finset.sum_congr rfl (fun k _ => h₂ j k)

include Slices MI in
/-- The exact two retained-score length windows on the native surface. -/
theorem native_retained_pair_statistic_lintegral_eq (hg : 3 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (τ δ : ℝ) :
    Measurable (nativeRetainedPairStatistic A hc T β τ δ) ∧
      (∫⁻ X, nativeRetainedPairStatistic A hc T β τ δ X ∂wpProbability G g n) =
        ∫⁻ X, allRetainedPairStatistic T τ δ X ∂wpProbability G g n := by
  change Measurable (nativePathPairStatistic A hc T β δ
      (fun a b => pantsWindowTest (retainedPairWindows τ δ a b))) ∧
    (∫⁻ X, nativePathPairStatistic A hc T β δ
      (fun a b => pantsWindowTest (retainedPairWindows τ δ a b)) X ∂wpProbability G g n) =
      ∫⁻ X, cataloguePathPairStatistic T (fun a b => pantsWindowTest (retainedPairWindows τ δ a b)) X
        ∂wpProbability G g n
  apply native_path_pair_statistic_lintegral_eq A hc T β W₀ Slices MI hg hn hLabels δ
  · intro a b
    exact pantsWindowTest_measurable _ (retained_pair_windows_measurable τ δ a b)
  · intro a b x hx i
    by_cases hp : ∀ i, x i ∈ retainedPairWindows τ δ a b i
    · exact retained_pair_windows_subset τ δ a b i (hp i)
    · exact (hx (by simp [pantsWindowTest,hp])).elim

/-- The two physical windows of the original L.2 isolation estimate.
    A pair may contribute through its inner or its outer scored waist. -/
def nativeIsolationPairTest (g n : ℕ) (R δ : ℝ) (a b : ℕ) (x : Fin 2 → ℝ) : ℝ≥0∞ :=
  pantsWindowTest (innerWindows (primitivePlanarEffectiveScale g n) R δ b) x +
  pantsWindowTest (outerWindows (primitivePlanarEffectiveScale g n) R δ a b) x

include Slices MI in
/-- The two rectangles appearing in L.2 are integrated on the original
    complete surface with the same two physical lengths. -/
theorem native_isolation_pair_statistic_lintegral_eq (hg : 3 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (R δ : ℝ) :
    let N := nativePathPairStatistic A hc T β δ (nativeIsolationPairTest g n R δ)
    Measurable N ∧ (∫⁻ X, N X ∂wpProbability G g n) =
      ∫⁻ X, allNestedPathStatistic T R δ X ∂wpProbability G g n := by
  intro N
  have hm (a b : ℕ) : Measurable (nativeIsolationPairTest g n R δ a b) :=
    (pantsWindowTest_measurable _ (inner_windows_measurable _ _ _ _)).add
      (pantsWindowTest_measurable _ (outer_windows_measurable _ _ _ _ _))
  have hs (a b : ℕ) (x : Fin 2 → ℝ) (hx : nativeIsolationPairTest g n R δ a b x ≠ 0) :
      ∀ i, x i ∈ Icc 0 δ := by
    by_cases hI : ∀ i, x i ∈ innerWindows (primitivePlanarEffectiveScale g n) R δ b i
    · exact fun i => inner_windows_subset _ _ _ _ i (hI i)
    by_cases hO : ∀ i, x i ∈ outerWindows (primitivePlanarEffectiveScale g n) R δ a b i
    · exact fun i => outer_windows_subset _ _ _ _ _ i (hO i)
    exact (hx (by simp [nativeIsolationPairTest,pantsWindowTest,hI,hO])).elim
  obtain ⟨hN,hEq⟩ := native_path_pair_statistic_lintegral_eq A hc T β W₀ Slices MI
    hg hn hLabels δ (nativeIsolationPairTest g n R δ) hm hs
  have hCat (X : WP₀) : cataloguePathPairStatistic T (nativeIsolationPairTest g n R δ) X =
      allNestedPathStatistic T R δ X := by
    unfold cataloguePathPairStatistic allNestedPathStatistic
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    split_ifs
    · simp only [nestedPathRectangleStatistic,subsetStatistic]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro o _
      unfold MulticurveTopology.orbitSum
      apply ENNReal.tsum_add
    · rfl
  exact ⟨hN,hEq.trans (lintegral_congr hCat)⟩

end WP.V5.Stage1.NestedPlanarOrbits
