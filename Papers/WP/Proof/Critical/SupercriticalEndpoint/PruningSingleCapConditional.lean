import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSingleCapNestedVolumes
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.LengthKernel
import Papers.WP.Proof.Local.PositiveGenusCutCount.Subset
import Papers.WP.Proof.Combinatorics.RootedNonleading.Subset
import Mathlib.MeasureTheory.Measure.Prod

/-! Testing the original nested attachment count against the outer physical length. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory
open scoped Classical ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.Stage1.PruningAttachment
open WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.RootedClasses
open WP.V5.Stage1.RootedNonleading WP.V5.CoefficientsVolume.Continuation
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.V5.AnnularMean

private def attachmentWeight (k a : ℕ) (t : ℝ) : ℝ :=
  (2 * (((k-a : ℕ) : ℝ)-1) / ((k : ℝ)-1))^2 * (Real.pi/t)

private def attachmentKernel {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (k a : ℕ) (L t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (attachmentWeight k a t * planarCapWPAllocationRatio G a (k-a) L t * t)

private def attachmentMark (k a : ℕ) (δ : ℝ) (φ : ℝ → ℝ≥0∞) (x : Fin 2 → ℝ) :
    ℝ≥0∞ :=
  if x 0 ∈ Ioc 0 δ ∧ x 1 ∈ Ioc 0 δ then
    φ (x 0) * ENNReal.ofReal (attachmentWeight k a (x 1))
  else 0

private theorem attachmentMark_measurable (k a : ℕ) (δ : ℝ) (φ : ℝ → ℝ≥0∞)
    (hφ : Measurable φ) : Measurable (attachmentMark k a δ φ) := by
  have hbox : MeasurableSet {x : Fin 2 → ℝ | x 0 ∈ Ioc 0 δ ∧ x 1 ∈ Ioc 0 δ} :=
    (measurableSet_Ioc.preimage (measurable_pi_apply 0)).inter
      (measurableSet_Ioc.preimage (measurable_pi_apply 1))
  unfold attachmentMark attachmentWeight
  exact ((hφ.comp (measurable_pi_apply 0)).mul (by fun_prop)).ite hbox measurable_const

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n : ℕ}

private theorem attachment_mark_integral_le (k a : ℕ) (hkn : k ≤ n)
    (ha : a ∈ Finset.Icc 1 (k-2)) (δ : ℝ) (φ : ℝ → ℝ≥0∞)
    (hφfinite : ∀ L, φ L ≠ ⊤) :
    (∫⁻ x : Fin 2 → ℝ in {x | ∀ e, 0 ≤ x e},
      attachmentMark k a δ φ x *
      ENNReal.ofReal ((∑ o ∈ rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
        (cuspNumbers n a (k-a)) (g := g) (n := n), (T.cut o.val).volumeProduct G x) /
        cuspVolume G g n) * ∏ e, ENNReal.ofReal (x e)) ≤
      ∫⁻ L in Ioc 0 δ, (φ L * ENNReal.ofReal (outerCapVolumeDensity (G := G) g n k L * L)) *
        ∫⁻ t in Ioc 0 δ, attachmentKernel G k a L t := by
  let s := Ioc (0:ℝ) δ
  let box : Set (Fin 2 → ℝ) := {x | x 0 ∈ s ∧ x 1 ∈ s}
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have hbox : MeasurableSet box :=
    (measurableSet_Ioc.preimage (measurable_pi_apply 0)).inter
      (measurableSet_Ioc.preimage (measurable_pi_apply 1))
  have horth : MeasurableSet {x : Fin 2 → ℝ | ∀ e, 0 ≤ x e} :=
    pants_orthant_measurable _
  have hsbox : box = e ⁻¹' (s ×ˢ s) := by
    ext x
    rfl
  let F (L t : ℝ) := φ L * ENNReal.ofReal (outerCapVolumeDensity (G := G) g n k L * L) *
    attachmentKernel G k a L t
  have hρ (L : ℝ) : 0 ≤ outerCapVolumeDensity (G := G) g n k L := by
    unfold outerCapVolumeDensity
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hR (L t : ℝ) : 0 ≤ planarCapWPAllocationRatio G a (k-a) L t := by
    unfold planarCapWPAllocationRatio
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have heq : a+(k-a) = k := by have := Finset.mem_Icc.mp ha; omega
  have hl : 2 ≤ k-a := by have := Finset.mem_Icc.mp ha; omega
  calc
    _ ≤ ∫⁻ x : Fin 2 → ℝ in box, F (x 0) (x 1) := by
      rw [← lintegral_indicator horth, ← lintegral_indicator hbox]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ box
      · have hx₀ : x 0 ∈ s := hx.1
        have hx₁ : x 1 ∈ s := hx.2
        have hxNonneg : ∀ e, 0 ≤ x e := by
          intro i
          fin_cases i
          · exact hx₀.1.le
          · exact hx₁.1.le
        rw [indicator_of_mem (show x ∈ {y : Fin 2 → ℝ | ∀ i, 0 ≤ y i} from hxNonneg), indicator_of_mem hx]
        have hmem : x 0 ∈ Ioc 0 δ ∧ x 1 ∈ Ioc 0 δ := hx
        rw [attachmentMark, ite_eq_left hmem, Fin.prod_univ_two]
        have h := actual_nested_cap_volume_density_le T (g := g) (n := n) a (k-a) hl (by omega) x hxNonneg
        rw [heq] at h
        refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h)) le_rfl).trans_eq ?_
        have hw : 0 ≤ attachmentWeight k a (x 1) := by
          unfold attachmentWeight
          exact mul_nonneg (sq_nonneg _) (div_nonneg Real.pi_pos.le hx₁.1.le)
        simp only [F, attachmentKernel, ENNReal.ofReal_mul (hρ _),
          ENNReal.ofReal_mul hw, ENNReal.ofReal_mul (mul_nonneg hw (hR _ _))]
        ac_rfl
      · rw [indicator_of_notMem hx]
        by_cases hxNonneg : x ∈ {x : Fin 2 → ℝ | ∀ e, 0 ≤ x e}
        · rw [indicator_of_mem hxNonneg]
          have hnmem : ¬(x 0 ∈ Ioc 0 δ ∧ x 1 ∈ Ioc 0 δ) := hx
          rw [attachmentMark, ite_eq_right hnmem, zero_mul, zero_mul]
        · rw [indicator_of_notMem hxNonneg]
    _ = ∫⁻ q : ℝ × ℝ in s ×ˢ s, F q.1 q.2
          ∂((volume : Measure ℝ).prod volume) := by
      rw [hsbox]
      exact (volume_preserving_piFinTwo (fun _ => ℝ)).setLIntegral_comp_preimage_emb
        e.measurableEmbedding (fun q => F q.1 q.2) (s ×ˢ s)
    _ ≤ ∫⁻ L in s, ∫⁻ t in s, F L t := by
      rw [← Measure.prod_restrict]
      exact lintegral_prod_le _
    _ = _ := by
      apply lintegral_congr
      intro L
      exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top (hφfinite L) ENNReal.ofReal_ne_top)

private theorem sum_lintegrals_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (I : Finset ℕ) (F : ℕ → α → ℝ≥0∞) :
    (∑ a ∈ I, ∫⁻ x, F a x ∂μ) ≤ ∫⁻ x, (∑ a ∈ I, F a x) ∂μ := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

variable (A : AmbientRealization H) (hc : CompleteAmbient A)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

/-- On the original surface, count ordered nested pairs with a fixed total
number of cusps in the outer cap and test its actual length against `φ`.
Each inner edge is weighted by the trimmed-mass and collar majorant. -/
def nativeNestedAttachmentTest (k : ℕ) (δ : ℝ) (φ : ℝ → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ a ∈ Finset.Icc 1 (k-2),
    ∑ o ∈ rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
      (cuspNumbers n a (k-a)) (g := g) (n := n),
      trueShapeLengthSum A hc β (T.cut o.val) δ (attachmentMark k a δ φ) X

include Slices MI in
/-- Uniform domination of the original tested nested-cap attachment
statistic by the outer cap's one-cut density. Finite Borel tests include
indicators of every Borel length set. The conditioning is on the outer
length under the ambient law. -/
theorem native_nested_attachment_test_expectation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (hg : 3 ≤ g) (hn : 1 ≤ n)
      (_hLabels : SourceLabelsAgree A hc β W₀ (show Stable g n by unfold Stable; omega))
      (k : ℕ), 2 ≤ k → k ≤ n → ∀ (δ : ℝ), δ ≤ 1 →
      ∀ (φ : ℝ → ℝ≥0∞), Measurable φ → (∀ L, φ L ≠ ⊤) →
      Measurable (nativeNestedAttachmentTest T A hc β k δ φ) ∧
      (∫⁻ X, nativeNestedAttachmentTest T A hc β k δ φ X ∂wpProbability G g n) ≤
        ENNReal.ofReal (C*δ) *
          ∫⁻ L in Ioc 0 δ, φ L * ENNReal.ofReal (outerCapVolumeDensity (G := G) g n k L * L) := by
  obtain ⟨C,hC,hBound⟩ := planar_cap_attachment_volume_integral_le P G
  refine ⟨C,hC,?_⟩
  intro hg hn hLabels k hk hkn δ hδ φ hφ hφfinite
  let I := Finset.Icc 1 (k-2)
  let J (a : ℕ) := rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
    (cuspNumbers n a (k-a)) (g := g) (n := n)
  let F (a : ℕ) := attachmentMark k a δ φ
  let B (a : ℕ) (o : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)) := trueShapeLengthSum A hc β (T.cut o.val) δ (F a)
  let V (a : ℕ) (o : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)) := T.orbitSum o.val (F a)
  let ρ (L : ℝ) := φ L * ENNReal.ofReal (outerCapVolumeDensity (G := G) g n k L * L)
  let μ := wpProbability G g n
  have hs : Stable g n := by unfold Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  have hF (a : ℕ) : Measurable (F a) := attachmentMark_measurable _ _ _ _ hφ
  have hcut (a : ℕ) (o : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)) : Measurable (B a o) ∧
      (∫⁻ X, B a o X ∂μ) = ∫⁻ X, V a o X ∂μ := by
    obtain ⟨hm,hi⟩ := actual_shape_length_weighted_integral A hc T MI W₀ Slices β hs hLabels
      h11 h20 o.val δ (F a) (hF a)
    have ht : (fun x => cutLengthTest 2 δ x * F a x) = F a := by
      funext x
      unfold F attachmentMark
      split_ifs with hx
      · have hbox : ∀ i, x i ∈ Icc 0 δ := by
          intro i
          fin_cases i
          · exact ⟨hx.1.1.le,hx.1.2⟩
          · exact ⟨hx.2.1.le,hx.2.2⟩
        rw [WP.V5.Local.PositiveCutCount.cutLengthTest_eq_pantsWindowTest]
        simp only [pantsWindowTest, ite_eq_left hbox, one_mul]
      · simp only [mul_zero]
    rw [ht] at hi
    refine ⟨hm,?_⟩
    simp only [μ,wpProbability,lintegral_smul_measure,smul_eq_mul,B,V]
    rw [hi]
  have hm (a : ℕ) : Measurable (fun X => ∑ o ∈ J a, B a o X) :=
    Finset.measurable_sum _ (fun o _ => (hcut a o).1)
  have hmV (a : ℕ) (o : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g := g) (n := n)) : Measurable (V a o) := MI.orbitSum_measurable _ _ (hF a)
  refine ⟨Finset.measurable_sum _ (fun a _ => hm a),?_⟩
  change (∫⁻ X, ∑ a ∈ I, ∑ o ∈ J a, B a o X ∂μ) ≤ _
  rw [lintegral_finsetSum _ (fun a _ => hm a)]
  calc
    _ ≤ ∑ a ∈ I, ∫⁻ L in Ioc 0 δ, ρ L * ∫⁻ t in Ioc 0 δ, attachmentKernel G k a L t := by
      apply Finset.sum_le_sum
      intro a ha
      have hEq : (∫⁻ X, ∑ o ∈ J a, B a o X ∂μ) =
          ∫⁻ X, subsetStatistic T pathSkeleton planarVertices (fun _ => 0) (J a) (F a) X ∂μ := by
        change (∫⁻ X, ∑ o ∈ J a, B a o X ∂μ) = ∫⁻ X, ∑ o ∈ J a, V a o X ∂μ
        rw [lintegral_finsetSum _ (fun o _ => (hcut a o).1),
          lintegral_finsetSum _ (fun o _ => hmV a o)]
        exact Finset.sum_congr rfl (fun o _ => (hcut a o).2)
      rw [hEq]
      exact (actual_subset_probability_integral_le T _ _ _ _ MI hg hn (F a) (hF a)).trans
        (attachment_mark_integral_le T (g := g) k a hkn ha δ φ hφfinite)
    _ ≤ ∫⁻ L in Ioc 0 δ, ∑ a ∈ I, ρ L * ∫⁻ t in Ioc 0 δ, attachmentKernel G k a L t :=
      sum_lintegrals_le I _
    _ ≤ ∫⁻ L in Ioc 0 δ, ENNReal.ofReal (C*δ) * ρ L := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with L hL
      rw [← Finset.mul_sum, mul_comm (ENNReal.ofReal (C*δ))]
      exact mul_le_mul' le_rfl (hBound k hk L δ ⟨hL.1.le,hL.2⟩ hδ)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end WP.V5.Stage1.PruningAttachment
