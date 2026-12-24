import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverCapMeans
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverNestedMean
import Papers.WP.Proof.Local.PositiveGenusCutCount.Subset
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The nested part of the cubic crossover is counted by the numerical
class of each actual two-cut descriptor, on the same WP law as the native
single-waist and disjoint-star catalogues. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.V5.Local.PositiveCutCount WP.Critical WP.RandomGeometry WP.Analysis
open WP.V5.Stage1.NestedPlanar WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

abbrev nativeCrossoverPathClasses (g n i j : ℕ) :=
  rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n)
    (cuspNumbers n (i+1) (j+2))

abbrev NativeCrossoverPathWindowsAtLift (X : G.Moduli g n (fun _ => 0))
    (lift : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass lift.group)
    (o : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n)) :=
  {σ : Window (A.model g n X) 2 (crossoverCapLength g) // Nonempty
    ((descriptor (A.model g n X) (hc g n X) lift labels σ).Isomorphism (T.cut o.val))}

abbrev NativeCrossoverPathWindows (X : G.Moduli g n (fun _ => 0))
    (o : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)) :=
  NativeCrossoverPathWindowsAtLift A hc T X (chosenSourceLift (A.model g n X).surface) (β X) o

/-- Geometric nested path frames in the original two-waist length interval.
The inner size is j+2, the intervening region has i+1 cusps, and the
outer size i+j+3 lies in the very same moving band. -/
abbrev NativeCrossoverNestedCandidatesAtLift (X : G.Moduli g n (fun _ => 0))
    (lift : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass lift.group) :=
  Σ j : ↥(crossoverCapBand g),
    Σ i : {i : Fin n // i.val+j.val+1 ∈ crossoverCapBand g ∧ i.val+1+(j.val+2) ≤ n},
      Σ o : ↥(nativeCrossoverPathClasses T g n i.val.val j.val),
        NativeCrossoverPathWindowsAtLift A hc T X lift labels o.val

abbrev NativeCrossoverNestedCandidates (X : G.Moduli g n (fun _ => 0)) :=
  NativeCrossoverNestedCandidatesAtLift A hc T X (chosenSourceLift (A.model g n X).surface) (β X)

private def nativePathTypeCount (i j : ℕ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ o ∈ nativeCrossoverPathClasses T g n i j,
    trueShapeLengthSum A hc β (T.cut o.val) (crossoverCapLength g) (fun _=>1) X

private theorem nativePathTypeCount_card (i j : ℕ) (X : G.Moduli g n (fun _=>0)) :
    nativePathTypeCount A hc T β i j X =
      (Fintype.card (Σ o : ↥(nativeCrossoverPathClasses T g n i j),
        NativeCrossoverPathWindows A hc T β X o.val):ℝ≥0∞) := by
  rw [nativePathTypeCount,Fintype.card_sigma,Nat.cast_sum,
    ← Finset.sum_coe_sort (nativeCrossoverPathClasses T g n i j)]
  apply Finset.sum_congr rfl
  intro o _
  unfold trueShapeLengthSum
  rw [tsum_fintype,Fintype.card_subtype,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> norm_num

/-- The physical nested catalogue enumerates exactly the truncated
actual path statistic, without assigning weak orbit tags to true tuples. -/
theorem native_crossover_nested_count_eq (X : G.Moduli g n (fun _=>0)) :
    (Fintype.card (NativeCrossoverNestedCandidates A hc T β X):ℝ≥0∞) =
      ∑ j ∈ crossoverCapBand g, ∑ i ∈ Finset.range n,
        if i+j+1 ∈ crossoverCapBand g ∧ i+1+(j+2) ≤ n then
          nativePathTypeCount A hc T β i j X else 0 := by
  classical
  dsimp only [NativeCrossoverNestedCandidates]
  rw [Fintype.card_sigma,Nat.cast_sum,
    ← Finset.sum_coe_sort (crossoverCapBand g)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  simp_rw [← nativePathTypeCount_card A hc T β]
  let guard (i : Fin n) := i.val+j.val+1∈crossoverCapBand g ∧ i.val+1+(j.val+2) ≤ n
  let f (i : Fin n) := nativePathTypeCount A hc T β i.val j.val X
  change (∑ i : Subtype guard, f i.val) = ∑ i : Fin n, if guard i then f i else 0
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun i => by simp [guard]) f).symm

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
private theorem nativePathTypeCount_law (hg : WP.Stable g n)
    (hLabels : SourceLabelsAgree A hc β W₀ hg) (h11 : (g,n) ≠ (1,1))
    (h20 : (g,n) ≠ (2,0)) (i j : ℕ) :
    Measurable (nativePathTypeCount A hc T β i j) ∧
      (∫⁻ X, nativePathTypeCount A hc T β i j X ∂wpProbability G g n) =
        ∫⁻ X, subsetStatistic T pathSkeleton planarVertices (fun _ => 0)
          (nativeCrossoverPathClasses T g n i j)
          (pantsWindowTest (fun _ => Icc 0 (crossoverCapLength g))) X ∂wpProbability G g n := by
  have law := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W₀ Slices β hg
  have he (o : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n)) :=
    true_shape_integral_eq_old A T hc β W₀ Slices hg law hLabels h11 h20 MI o.val (crossoverCapLength g)
  have hm (o : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n)) :=
    MI.orbitSum_measurable o.val (pantsWindowTest (fun _ : Fin 2 => Icc 0 (crossoverCapLength g)))
      (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc))
  refine ⟨Finset.measurable_sum _ (fun o _ => (he o).1),?_⟩
  unfold nativePathTypeCount subsetStatistic
  rw [lintegral_finsetSum _ (fun o _ => (he o).1),lintegral_finsetSum _ (fun o _ => hm o)]
  apply Finset.sum_congr rfl
  intro o _
  simp only [wpProbability,lintegral_smul_measure,smul_eq_mul,(he o).2,
    cutLengthTest_eq_pantsWindowTest]

include Slices MI in
/-- Same-WP measurability and equality of the actual finite nested-count
expectation with the original integrated P.4 nested statistic. -/
theorem native_crossover_nested_count_mean_eq (hg : WP.Stable g n)
    (hLabels : SourceLabelsAgree A hc β W₀ hg) (h11 : (g,n) ≠ (1,1))
    (h20 : (g,n) ≠ (2,0)) :
    let N := fun X => (Fintype.card (NativeCrossoverNestedCandidates A hc T β X):ℝ≥0∞)
    Measurable N ∧ (∫⁻ X, N X ∂wpProbability G g n) =
      ∫⁻ X, originalCrossoverNestedPathCount T X ∂wpProbability G g n := by
  intro N
  let guard (i j : ℕ) := i+j+1 ∈ crossoverCapBand g ∧ i+1+(j+2) ≤ n
  let f (i j : ℕ) (X : G.Moduli g n (fun _=>0)) :=
    if guard i j then nativePathTypeCount A hc T β i j X else 0
  let h (i j : ℕ) (X : G.Moduli g n (fun _=>0)) :=
    if guard i j then subsetStatistic T pathSkeleton planarVertices (fun _ => 0)
      (nativeCrossoverPathClasses T g n i j) (pantsWindowTest (fun _ => Icc 0 (crossoverCapLength g))) X else 0
  have hf (i j : ℕ) : Measurable (f i j) := by
    dsimp only [f]
    split_ifs
    · exact (nativePathTypeCount_law A hc T β W₀ Slices MI hg hLabels h11 h20 i j).1
    · exact measurable_const
  have hh (i j : ℕ) : Measurable (h i j) := by
    dsimp only [h]
    split_ifs
    · exact subsetStatistic_measurable T _ _ _ _ MI _ (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc))
    · exact measurable_const
  have heq (i j : ℕ) : (∫⁻ X, f i j X ∂wpProbability G g n) =
      ∫⁻ X, h i j X ∂wpProbability G g n := by
    by_cases hij : guard i j
    · simpa only [f,h,ite_eq_left hij] using
        (nativePathTypeCount_law A hc T β W₀ Slices MI hg hLabels h11 h20 i j).2
    · simp only [f,h,ite_eq_right hij]
  have hN : N = fun X => ∑ j ∈ crossoverCapBand g, ∑ i ∈ Finset.range n, f i j X :=
    funext (native_crossover_nested_count_eq A hc T β)
  rw [hN]
  refine ⟨Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun i _ => hf i j)),?_⟩
  change (∫⁻ X, (∑ j ∈ crossoverCapBand g, ∑ i ∈ Finset.range n, f i j X) ∂wpProbability G g n) =
    ∫⁻ X, (∑ j ∈ crossoverCapBand g, ∑ i ∈ Finset.range n, h i j X) ∂wpProbability G g n
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun i _ => hf i j)),
    lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun i _ => hh i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_finsetSum _ (fun i _ => hf i j),lintegral_finsetSum _ (fun i _ => hh i j)]
  exact Finset.sum_congr rfl (fun i _ => heq i j)

variable (sourceLabels : ∀ X : G.Moduli g n (fun _ => 0),
  Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)

include Slices MI in
/-- The same ordered nested-path mean on the certified WP lift. -/
theorem native_crossover_nested_count_mean_on_wp_lift (hg : WP.Stable g n)
    (hLabels : WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
      (chosenAmbientWPLift W₀ g n) sourceLabels hg)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) :
    let N := fun X => (Fintype.card (NativeCrossoverNestedCandidatesAtLift A hc T X
      (chosenAmbientWPLift W₀ g n X) (sourceLabels X)) : ℝ≥0∞)
    Measurable N ∧ (∫⁻ X, N X ∂wpProbability G g n) =
      ∫⁻ X, originalCrossoverNestedPathCount T X ∂wpProbability G g n :=
  native_crossover_nested_count_mean_eq A hc T sourceLabels W₀ Slices MI hg hLabels h11 h20

/-- The same finite nested count, split by the original cusp-size guard. -/
theorem native_crossover_nested_count_eq_on_wp_lift (X : G.Moduli g n (fun _ => 0)) :
    let lift := chosenAmbientWPLift W₀ g n X
    (Fintype.card (NativeCrossoverNestedCandidatesAtLift A hc T X lift (sourceLabels X)) : ℝ≥0∞) =
      ∑ j ∈ crossoverCapBand g, ∑ i ∈ Finset.range n,
        if i + j + 1 ∈ crossoverCapBand g ∧ i + 1 + (j + 2) ≤ n then
          (Fintype.card (Σ o : ↥(nativeCrossoverPathClasses T g n i j),
            NativeCrossoverPathWindowsAtLift A hc T X lift (sourceLabels X) o.val) : ℝ≥0∞)
        else 0 := by
  have h := native_crossover_nested_count_eq A hc T sourceLabels X
  simp_rw [nativePathTypeCount_card A hc T sourceLabels] at h
  exact h

end WP.V5.DenseCapCount
