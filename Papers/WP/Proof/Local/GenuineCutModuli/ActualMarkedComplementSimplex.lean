import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedPositiveIntegral
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeConditionalEstimate

/-! The positive-face fibre kernel equals the conditional simplex in (K.11). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.GenuineChildCut
open WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation
open WP.V5.DenseGeometry.LengthSimplex WP.V5.Critical.DisjointPants
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation

open private markedLengths_continuous markedLengths_nonneg
    from Papers.WP.Proof.Critical.MovingEdgeBoundaryCost

universe u v w z

set_option maxHeartbeats 2200000 in
-- Both presentations of the normalized integrand use the original component labels.
theorem positive_face_simplex_kernel {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
    {g N ν r : ℕ} (hg : Stable g N) (hN : 1 ≤ N)
    (o : T.Orbit g N ν) (hr : r ≤ N) (s : Fin r → ℝ) (hs : ∀ i, 0 ≤ s i) (B : ℝ) :
    let D := T.cut o
    let old := activeBoundaryLengths hr s
    conditionalComplementOrbitIntegral T o hr s B =
      T.coefficient o * (∫⁻ x : PositiveLengths ν,
        (simplex ν B).indicator (fun _ => (1 : ℝ≥0∞)) x.val *
        ((Measure.pi fun c => G.wpMeasure (D.genus c) (D.boundaryCount c)
          (inheritedCutLengths D c old x.val)) univ * ∏ i, ENNReal.ofReal (x.val i)) /
            ENNReal.ofReal (wpVolume G g N old) ∂positiveLengthMeasure) := by
  classical
  let D := T.cut o
  let old := activeBoundaryLengths hr s
  have hstable := T.cut_stable o
  let f (x : Fin ν → ℝ) :=
    ((∏ c, wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D old x c)) /
      wpVolume G g N old) * ∏ e, x e
  let F (x : Fin ν → ℝ) :=
    ((∏ c, boundaryVolumeModel P (D.genus c) (D.boundaryCount c) (markedLengths D old x c)) /
      wpVolume G g N old) * ∏ e, x e
  have hOld : ∀ j, 0 ≤ old j := activeBoundaryLengths_nonneg hr s hs
  have hAgree : EqOn f F (simplex ν B) := by
    intro x hx
    dsimp only [f, F]
    congr 2
    apply Finset.prod_congr rfl
    intro c _
    exact Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (hstable c)
      (markedLengths_nonneg D old x hOld hx.1 c)
  have hVol (c : Fin D.components) :
      Continuous (fun x : Fin ν → ℝ =>
        boundaryVolumeModel P (D.genus c) (D.boundaryCount c) (markedLengths D old x c)) := by
    have hb : Continuous (boundaryVolumeModel P (D.genus c) (D.boundaryCount c)) := by
      unfold boundaryVolumeModel
      fun_prop
    exact hb.comp (markedLengths_continuous D old c)
  have hF : Continuous F := by
    refine ((continuous_finsetProd _ (fun c _ => hVol c)).div_const _).mul ?_
    fun_prop
  have hf : IntegrableOn f (simplex ν B) :=
    (integrableOn_congr_fun hAgree (simplex_measurable ν B)).mpr
      (hF.continuousOn.integrableOn_compact (simplex_compact ν B))
  have hV₀ := actual_cusp_volume_positive P G g N hg (by omega)
  have hV : 0 < wpVolume G g N old := hV₀.trans_le (by
    simpa only [one_mul] using (le_div_iff₀ hV₀).mp
      (geometric_boundary_majorant_nonempty P G g N hg (by omega) old hOld).1)
  have hNon : ∀ᵐ x ∂volume.restrict (simplex ν B), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem (simplex_measurable ν B)] with x hx
    exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      hV.le) (Finset.prod_nonneg fun e _ => hx.1 e)
  let U := {x : Fin ν → ℝ | ∀ i, 0 < x i}
  have hU : MeasurableSet U := by
    simp only [U, ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (measurable_pi_apply i)
  let I := (simplex ν B).indicator (fun x => ENNReal.ofReal (f x))
  have hI : U.indicator I = I := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    by_cases h : x ∈ simplex ν B
    · obtain ⟨i, hi⟩ := not_forall.mp (show ¬∀ i, 0 < x i from hx)
      have hz : x i = 0 := le_antisymm (le_of_not_gt hi) (h.1 i)
      have hz' : (∏ i, x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      simp [I, h, f, hz']
    · exact (indicator_of_notMem h _).symm
  unfold conditionalComplementOrbitIntegral
  dsimp only
  refine congrArg (fun u => T.coefficient o * u) ?_
  calc
    ENNReal.ofReal (∫ x in simplex ν B, f x) = ∫⁻ x : PositiveLengths ν, I x.val
        ∂positiveLengthMeasure := by
      rw [ofReal_integral_eq_lintegral_ofReal hf hNon,
        ← lintegral_indicator (simplex_measurable ν B)]
      change (∫⁻ x, I x) = ∫⁻ x : U, I x.val ∂Measure.comap Subtype.val volume
      rw [lintegral_subtype_comap hU I, ← lintegral_indicator hU, hI]
    _ = _ := by
      refine lintegral_congr fun x => ?_
      by_cases hx : x.val ∈ simplex ν B
      · have hlen (c : Fin D.components) :
            inheritedCutLengths (T.cut o) c (activeBoundaryLengths hr s) x.val =
              markedLengths D old x.val c := by
          change inheritedCutLengths D c old x.val = markedLengths D old x.val c
          funext i
          unfold inheritedCutLengths markedLengths
          cases (Fintype.equivFin (D.Boundary c)).symm i <;> rfl
        let μ (c : Fin D.components) := G.wpMeasure (D.genus c) (D.boundaryCount c)
          (inheritedCutLengths D c old x.val)
        have hfin (c : Fin D.components) : μ c univ ≠ ⊤ := by
          apply G.finite_volume _ _ _ (hstable c)
          change ∀ i, 0 ≤ inheritedCutLengths (T.cut o) c (activeBoundaryLengths hr s) x.val i
          rw [hlen c]
          exact markedLengths_nonneg D old x.val hOld hx.1 c
        let _ (c : Fin D.components) : IsFiniteMeasure (μ c) :=
          ⟨lt_top_iff_ne_top.mpr (hfin c)⟩
        have hMass (c : Fin D.components) : μ c univ = ENNReal.ofReal
            (wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D old x.val c)) := by
          rw [← hlen c]
          exact (ENNReal.ofReal_toReal (hfin c)).symm
        simp only [I, indicator_of_mem hx, one_mul]
        change ENNReal.ofReal (f x.val) =
          ((Measure.pi μ) univ * ∏ i, ENNReal.ofReal (x.val i)) / _
        rw [Measure.pi_univ]
        have hwp (c : Fin D.components) : 0 ≤ wpVolume G (D.genus c) (D.boundaryCount c)
            (markedLengths D old x.val c) := ENNReal.toReal_nonneg
        unfold f
        rw [ENNReal.ofReal_mul' (Finset.prod_nonneg (fun i _ => hx.1 i)),
          ENNReal.ofReal_div_of_pos hV,
          ENNReal.ofReal_prod_of_nonneg (fun i _ => hx.1 i),
          ENNReal.ofReal_prod_of_nonneg (fun c _ => hwp c)]
        simp only [hMass, div_eq_mul_inv]
        exact mul_right_comm _ _ _
      · simp [I, hx]

end WP.V5.GenuineChildCut
