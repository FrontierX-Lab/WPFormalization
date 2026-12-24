import Papers.WP.Proof.Spectral.Supercritical.ActualRates.AscendingStar
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.PhysicalSpectrumTransfer
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CollapseQuarterRank

/-! The original ordered positive spectrum in the shrinking window of §17. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates

open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount WP.Probability
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.ActualLowSpaceJ WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.SupercriticalStar WP.V5.DenseShifts
open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (Reg : SpectralClassicalRegularity W hGraph)

/-- Below one quarter the ordered rank is equivalent to the closed count
of the actual unscaled positive eigenspaces of the same source operator. -/
theorem original_unscaled_positive_rank_prefix_iff {g n : ℕ}
    (hg : 1 ≤ g) (hn : 2 ≤ n) (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (hA : 0 < supercriticalScale P g n)
    (k : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (h₄ : Λ < 1/4) :
    sourceDensePositiveQuarterRank W hGraph Reg g n k X ≤ Λ ↔
      (k : ℝ≥0∞) < ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (hGraph g n hs X) {e | e.val ≤ Λ} := by
  let a := supercriticalScale P g n
  let t : ℝ≥0 := ⟨a * Λ,mul_nonneg hA.le hΛ⟩
  have htt : (t : ℝ) < a/4 := by
    change a * Λ < a/4
    rw [← mul_one_div]
    exact mul_lt_mul_of_pos_left h₄ hA
  have h := source_dense_positive_quarter_rank_prefix_iff W hGraph Reg g n k X hA t htt
  have hcount := original_Ag_prefix_measure A T AC W hGraph Reg hg hn X hs t
  have ht : (t:ℝ)/a = Λ := by
    change (a*Λ)/a = Λ
    exact mul_div_cancel_left₀ _ hA.ne'
  rw [ht] at hcount
  rw [← hcount,Nat.cast_lt]
  change _ ≤ Λ ↔ _
  change a * sourceDensePositiveQuarterRank W hGraph Reg g n k X ≤ a*Λ ↔ _ at h
  exact ⟨fun hr => h.mp (mul_le_mul_of_nonneg_left hr hA.le),
    fun hr => le_of_mul_le_mul_left (h.mpr hr) hA⟩

/-- The §17 comparison at every actual rank in the shrinking window, with
no assumption that a separate list of subquarter eigenvalues exists. -/
theorem original_supercritical_ordered_window_comparison
    (C : CollarGeometry G H T) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop)
    (a C_M t : ℝ) (ha : 0 < a) (hC : 0 < C_M) (ht : 0 ≤ t) :
    let q (g : ℕ) := primitivePlanarEffectiveScale g (n g)
    let dist (g : ℕ) := supercriticalWindowDistortion (q g) a C_M t
    Tendsto dist atTop (𝓝 1) ∧
      ∀ᶠ g in atTop, ∀ {r : ℕ} (hs : Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0))
        (o : T.Orbit g (n g) r) (f : Fin r → H.Primitive g (n g) X) (hf : T.orbitMem o X f),
        let B := A.model g (n g) X
        let hc := AC.complete_domain g (n g) X
        let l := sourceLift W g (n g) hs X
        letI : DiscreteTopology l.group := source_lift_discrete B.surface l
        letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
        let F := cutClasses B.surface hc B.curves l (physicalCut A X f)
        let pieces := (Cuts.cut o X f hf).piece
        let (δ,b,K,R,τ) := supercriticalCutoffs (q g) C_M
        ∀ (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F),
          (∀ i, sourceImage B hc l F (p i) = (pieces i).point '' intrinsicInterior (pieces i).model) →
          ∀ (side : Fin r → Finset (Fin (T.cut o).components)) (root : Fin (T.cut o).components),
          0 < (T.cut o).genus root →
          (∀ i, (T.cut o).IsSide i (side i)) → (∀ i, (T.cut o).SideGenus (side i) 0) →
          (∀ i, (((T.cut o).cuspSet (side i)).card : ℝ) ≤ K) →
          (∀ i, H.length (f i) ≤ δ) → X ∉ nestedPathEvent T (physicalP*R) δ →
          (∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
            (pieceDomain l.group F (p i))
            (pieceDomain_interior_nonempty l.group F (p i) (hp i)) (supercriticalPieceGap (q g) a)) →
          let E := retainedSourceEdges A T AC o X f l p side (actualTrimmedAmbient l.group F b) b τ
          let m₀ := nativeRetainedRootMass A T AC o X f l p side b τ
          let m := nativeRetainedLeafMass A T AC o X f l p side b τ
          let κ := nativeRetainedConductance A T AC o X f l p side b τ
          ∀ j : Fin (Fintype.card (Fin E.card)),
          let μ := (starMatrix_hermitian m₀ m κ).eigenvalues₀ j.rev
          let rank := sourceDensePositiveQuarterRank W hGraph Reg g (n g) j.val X
          μ ≤ t / Real.sqrt (q g) →
            0 < rank ∧ rank < 1/4 ∧ μ / dist g ≤ rank ∧ rank ≤ μ ∧
            supercriticalScale P g (n g) * rank =
              (orderedPoint (sourceDenseSpectrumPointAg W hGraph Reg g (n g) X) j.val).toReal := by
  dsimp only
  have hQ := primitive_planar_scale_tendsto_atTop n hn
  have hwin := hQ.eventually (supercritical_comparison_window a C_M t ha hC ht)
  obtain ⟨hdist,hcomp⟩ := actual_supercritical_window_count_sandwich A T AC Cuts C n hn a C_M t ha hC ht
  refine ⟨hdist,?_⟩
  filter_upwards [hwin,hcomp,eventually_ge_atTop (17:ℕ),
    (pants_fast_cusps_tendsto_atTop n hn).eventually_ge_atTop 2] with g hwin hcomp hg hn₂
  intro r hs X o f hf p hp hY side root hroot hside hgen hcap hlen hX hgap j hμWin
  let q := primitivePlanarEffectiveScale g (n g)
  let d := supercriticalWindowDistortion q a C_M t
  let b := (supercriticalCutoffs q C_M).2.1
  let δ := (supercriticalCutoffs q C_M).1
  let R := (supercriticalCutoffs q C_M).2.2.2.1
  let τ := (supercriticalCutoffs q C_M).2.2.2.2
  let l := sourceLift W g (n g) hs X
  let hG := hGraph g (n g) hs X
  let m₀ := nativeRetainedRootMass A T AC o X f l p side b τ
  let m := nativeRetainedLeafMass A T AC o X f l p side b τ
  let κ := nativeRetainedConductance A T AC o X f l p side b τ
  let μ := (starMatrix_hermitian m₀ m κ).eigenvalues₀ j.rev
  let rank := sourceDensePositiveQuarterRank W hGraph Reg g (n g) j.val X
  have hg₁ : 1 ≤ g := by omega
  obtain ⟨hq,hb,hsmall,hδ,hcollar,_hR,_hK,_hγ,hd,hFor⟩ := hwin
  have hl (i : Fin r) : H.length (f i) < b := (hlen i).trans_lt (hδ.trans_lt (by linarith))
  obtain ⟨hiso,_,_⟩ := actual_native_retained_edge_root_leaf A T AC Cuts C o X f hf l hg
    p hp hY root hroot side hside hgen b R δ hδ hcollar hq hlen hX
  have hm₀ : 0 < m₀ := actual_retained_root_mass_pos A T AC Cuts o X f hf l p hp hY
    side hside hgen root hroot b τ hb.le hl hsmall (fun i hi => (hiso i hi).1)
  obtain ⟨hm,hκ⟩ := actual_selected_masses_conductances_pos A T AC o X f l p side b τ hl
  have hStar (u : ℝ) := weighted_star_increasing_eigenvalue_prefix_iff m₀ m κ hm₀ hm hκ j u
  have hμ0 : 0 < μ := by
    by_contra! hnμ
    have hs0 := (hStar 0).mpr hnμ
    have hz : starPositiveCount m₀ m κ 0 = 0 := by
      unfold starPositiveCount
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ h
      exact (not_lt_of_ge h.2) h.1
    rw [hz] at hs0
    omega
  have hnc := actual_source_cusp_not_compact W g (n g) hs X (by omega)
  have hCount := hcomp X o f hf l p hp hY side root hroot hside hgen hcap hlen hX hgap hG hnc
  have hA : 0 < supercriticalScale P g (n g) := by
    unfold supercriticalScale physicalP
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos
      (pantsScale_positive g (n g) hg₁ hn₂) (dense_parameters_positive P g (n g) hg₁ hn₂).2.2.2.1))
  have hμ₄ := (hFor μ ⟨hμ0.le,hμWin⟩).1
  have hμCount := (Nat.cast_lt (α := ℝ≥0∞)).mpr ((hStar μ).mpr le_rfl)
  have hRankμ : rank ≤ μ := (original_unscaled_positive_rank_prefix_iff A T AC W hGraph Reg hg₁ hn₂ hs X hA
    j.val μ hμ0.le hμ₄).mpr (hμCount.trans_le (hCount μ ⟨hμ0.le,hμWin⟩).1)
  have hRank₄ : rank < 1/4 := hRankμ.trans_lt hμ₄
  have hRank₀ : 0 ≤ rank := by
    simp only [rank,sourceDensePositiveQuarterRank,ite_eq_left hA]
    exact div_nonneg ENNReal.toReal_nonneg hA.le
  have hRankCount := (original_unscaled_positive_rank_prefix_iff A T AC W hGraph Reg hg₁ hn₂ hs X hA
    j.val rank hRank₀ hRank₄).mp le_rfl
  have hMuRank := (hStar (d*rank)).mp ((Nat.cast_lt (α := ℝ≥0∞)).mp
    (hRankCount.trans_le (hCount rank ⟨hRank₀,hRankμ.trans hμWin⟩).2))
  have hdPos : 0 < d := zero_lt_one.trans_le hd
  have hRankLow : μ/d ≤ rank := (div_le_iff₀ hdPos).mpr (by simpa only [mul_comm] using hMuRank)
  refine ⟨(div_pos hμ0 hdPos).trans_le hRankLow,hRank₄,hRankLow,hRankμ,?_⟩
  let ν : ℝ≥0 := ⟨supercriticalScale P g (n g) * rank,mul_nonneg hA.le hRank₀⟩
  have hν : (ν : ℝ) < supercriticalScale P g (n g)/4 := by
    change supercriticalScale P g (n g) * rank < _
    rw [←mul_one_div]
    exact mul_lt_mul_of_pos_left hRank₄ hA
  have hRankSmall := (source_dense_positive_quarter_rank_prefix_iff W hGraph Reg g (n g) j.val X hA ν hν).mp le_rfl
  let ξ := sourceDenseSpectrumPointAg W hGraph Reg g (n g) X
  have hνcap : ν ≤ sourceDenseQuarterCap (P := P) g (n g) := by
    rw [← NNReal.coe_le_coe,sourceDenseQuarterCap,Real.coe_toNNReal _ (by positivity)]
    exact hν.le
  have hmono : ξ.count ℝ≥0 (nnrealPrefixWindow ν) ≤
      ξ.count ℝ≥0 (nnrealPrefixWindow (sourceDenseQuarterCap (P := P) g (n g))) := by
    rw [← Nat.cast_le (α := ℝ≥0∞),← ξ.count_spec,← ξ.count_spec]
    exact measure_mono (Iic_subset_Iic.mpr hνcap)
  exact source_dense_positive_quarter_rank_eq_ordered W hGraph Reg g (n g) j.val X hA
    (hRankSmall.trans_le hmono)

end WP.V5.Stage1.SupercriticalActualRates
