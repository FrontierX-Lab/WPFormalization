import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCapCardinality
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverDisjointMean
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The native cubic cap and disjoint-star lists have the original
WP count means. Their geometric candidates can be consumed directly
by the physical cutoff screen and the common-parent trial bound. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.RandomGeometry WP.Critical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- Actual finite cap candidates in the original moving cubic band. -/
abbrev NativeCrossoverCandidatesAtLift (X : G.Moduli g n (fun _ => 0))
    (lift : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass lift.group) :=
  Σ j : ↥(crossoverCapBand g), NativePlanarStarCandidatesAtLift A hc T (crossoverCapLength g) X
    (fun _ : Fin 1 => j.val + 2) lift labels

abbrev NativeCrossoverCandidates (X : G.Moduli g n (fun _=>0)) :=
  NativeCrossoverCandidatesAtLift A hc T X (chosenSourceLift (A.model g n X).surface) (β X)

/-- Actual finite ordered two-waist stars in the same original band. -/
abbrev NativeCrossoverDisjointCandidatesAtLift (X : G.Moduli g n (fun _ => 0))
    (lift : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass lift.group) :=
  Σ j : Fin 2 → ↥(crossoverCapBand g),
    NativePlanarStarCandidatesAtLift A hc T (crossoverCapLength g) X
      (fun i => (j i).val + 2) lift labels

abbrev NativeCrossoverDisjointCandidates (X : G.Moduli g n (fun _=>0)) :=
  NativeCrossoverDisjointCandidatesAtLift A hc T X (chosenSourceLift (A.model g n X).surface) (β X)

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- The actual finite geometric list has the original P.4 mean μ,
with its own native cutoff data kept on the same sampled parent. -/
theorem native_crossover_cap_count_mean_eq
    (hg : WP.Stable g n) (hg₁ : 1 ≤ g) (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) :
    let Z := fun X => (Fintype.card (NativeCrossoverCandidates A hc T β X):ℝ≥0∞)
    Measurable Z ∧ (∫⁻ X, Z X ∂wpProbability G g n) =
      ∫⁻ X, (originalCrossoverCapCount H X:ℝ≥0∞) ∂wpProbability G g n := by
  intro Z
  let J := ↥(crossoverCapBand g)
  let L := crossoverCapLength g
  let f (j : J) := nativePlanarStarWindowCount A hc T β (fun _ : Fin 1 => j.val+2) L
  have hZ : Z = fun X => ∑ j : J, f j X := by
    funext X
    dsimp only [Z,NativeCrossoverCandidates]
    rw [Fintype.card_sigma,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => (
      native_planar_star_window_count_eq_card A hc T β L X (fun _ : Fin 1 => j.val+2)).symm)
  have hLaw (j : J) := native_one_waist_window_count_law A hc T β W₀ Slices MI hg hg₁
    hLabels h11 h20 (j.val+2) L
  rw [hZ]
  refine ⟨Finset.measurable_sum _ (fun j _ => (hLaw j).1),?_⟩
  rw [lintegral_finsetSum _ (fun j _ => (hLaw j).1)]
  simp_rw [(hLaw _).2]
  rw [Finset.sum_coe_sort (crossoverCapBand g) (fun j =>
    ∫⁻ X : G.Moduli g n (fun _=>0), (H.planarCount X (j+2) L:ℝ≥0∞) ∂wpProbability G g n)]
  simp only [originalCrossoverCapCount,Nat.cast_sum]
  exact (lintegral_finsetSum _ (fun j _ =>
    (measurable_of_countable (fun a : ℕ => (a:ℝ≥0∞))).comp
      (H.measurable_planarCount g n (j+2) L))).symm

private theorem star_window_ioc_eq_icc {r : ℕ} (k : Fin r → ℕ) (L : ℝ)
    (X : G.Moduli g n (fun _=>0)) :
    generalPlanarStarWindowSum T g n r k (pantsWindowTest (fun _=> Ioc 0 L)) X =
      generalPlanarStarWindowSum T g n r k (pantsWindowTest (fun _=> Icc 0 L)) X := by
  unfold generalPlanarStarWindowSum
  apply tsum_congr
  intro o
  unfold MulticurveTopology.orbitSum
  apply tsum_congr
  intro γ
  have h : (∀ i, H.length (γ.val i) ∈ Ioc 0 L) ↔ (∀ i, H.length (γ.val i) ∈ Icc 0 L) :=
    ⟨fun a i => ⟨(a i).1.le,(a i).2⟩,fun a i => ⟨H.length_pos _,(a i).2⟩⟩
  simp only [pantsWindowTest,h]
  split_ifs <;> rfl

include Slices MI in
/-- The original P.4 disjoint-star mean is now on the very same finite
geometric star list that gives the disjoint singleton cap trials. -/
theorem native_crossover_disjoint_count_mean_eq
    (hg : WP.Stable g n) (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) :
    let D := fun X => (Fintype.card (NativeCrossoverDisjointCandidates A hc T β X):ℝ≥0∞)
    Measurable D ∧ (∫⁻ X, D X ∂wpProbability G g n) =
      ∫⁻ X, (∑ j : Fin 2 → ↥(crossoverCapBand g), generalPlanarStarWindowSum T g n 2
        (fun i => (j i).val+2) (pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g))) X)
          ∂wpProbability G g n := by
  intro D
  let J := Fin 2 → ↥(crossoverCapBand g)
  let L := crossoverCapLength g
  let f (j : J) := nativePlanarStarWindowCount A hc T β (fun i => (j i).val+2) L
  have hD : D = fun X => ∑ j : J, f j X := by
    funext X
    dsimp only [D,NativeCrossoverDisjointCandidates]
    rw [Fintype.card_sigma,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => (
      native_planar_star_window_count_eq_card A hc T β L X (fun i => (j i).val+2)).symm)
  have hLaw (j : J) := native_planar_star_window_count_law A hc T β W₀ Slices MI hg hLabels h11 h20
    (fun i => (j i).val+2) L
  rw [hD]
  refine ⟨Finset.measurable_sum _ (fun j _ => (hLaw j).1),?_⟩
  rw [lintegral_finsetSum _ (fun j _ => (hLaw j).1)]
  simp_rw [star_window_ioc_eq_icc T,(hLaw _).2]
  have hM (j : J) : Measurable (generalPlanarStarWindowSum T g n 2 (fun i => (j i).val+2)
      (pantsWindowTest (fun _ => Icc 0 L))) := by
    change Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      ∑' o : GeneralPlanarStarOrbit T g n 2 (fun i => (j i).val+2),
        T.orbitSum o.val (pantsWindowTest (fun _ => Icc 0 L)) X)
    exact Measurable.tsum fun o => MI.orbitSum_measurable o.val _
      (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc))
  exact (lintegral_finsetSum _ (fun j _ => hM j)).symm

section CertifiedSource

variable (sourceLabels : ∀ X : G.Moduli g n (fun _ => 0),
  Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)

include Slices MI in
/-- The same finite cubic cap mean on the certified WP lift. -/
theorem native_crossover_cap_count_mean_on_wp_lift
    (hg : WP.Stable g n) (hg₁ : 1 ≤ g)
    (hLabels : WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
      (chosenAmbientWPLift W₀ g n) sourceLabels hg)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) :
    let Z := fun X => (Fintype.card (NativeCrossoverCandidatesAtLift A hc T X
      (chosenAmbientWPLift W₀ g n X) (sourceLabels X)) : ℝ≥0∞)
    Measurable Z ∧ (∫⁻ X, Z X ∂wpProbability G g n) =
      ∫⁻ X, (originalCrossoverCapCount H X : ℝ≥0∞) ∂wpProbability G g n :=
  native_crossover_cap_count_mean_eq A hc T sourceLabels W₀ Slices MI hg hg₁ hLabels h11 h20

include Slices MI in
/-- The same ordered disjoint mean on the certified WP lift. -/
theorem native_crossover_disjoint_count_mean_on_wp_lift
    (hg : WP.Stable g n)
    (hLabels : WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
      (chosenAmbientWPLift W₀ g n) sourceLabels hg)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) :
    let D := fun X => (Fintype.card (NativeCrossoverDisjointCandidatesAtLift A hc T X
      (chosenAmbientWPLift W₀ g n X) (sourceLabels X)) : ℝ≥0∞)
    Measurable D ∧ (∫⁻ X, D X ∂wpProbability G g n) =
      ∫⁻ X, (∑ j : Fin 2 → ↥(crossoverCapBand g), generalPlanarStarWindowSum T g n 2
        (fun i => (j i).val + 2) (pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g))) X)
          ∂wpProbability G g n :=
  native_crossover_disjoint_count_mean_eq A hc T sourceLabels W₀ Slices MI hg hLabels h11 h20

end CertifiedSource

end WP.V5.DenseCapCount
