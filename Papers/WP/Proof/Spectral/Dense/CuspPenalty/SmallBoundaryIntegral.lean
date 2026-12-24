import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NoComplementWeighted
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.SourceIntegral

/-! Actual WP integrability and the length factor of the four small-boundary
rows in (R.15). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u v w z

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.V5.CompetingCuts
open Set MeasureTheory
open scoped ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The actual WP integral for every original small-boundary rooted cut
is finite and bounded using the same zero-boundary product with one
exponential in the central genus. The original orientation weight is retained. -/
theorem actual_small_boundary_weighted_integrable (MI : MirzakhaniIntegration G H T) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ g n r : ℕ, 3 ≤ g → 1 ≤ n → 1 ≤ r → r ≤ 2 →
        ∀ (o : T.Orbit g n r) (c : Fin (T.cut o).components),
        (∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c) →
        1 ≤ reducedCutComplexity (T.cut o) c →
        (positiveComplement (T.cut o) c).Nonempty → ∀ u ∈ Icc (0:ℝ) 1,
          let D := T.cut o
          let d := (reducedCutComplexity D c).toNat
          let L := 4*Real.pi*u*(d:ℝ)
          let f := T.orbitSum o (sumLengthTest r L)
          Integrable (fun X => (f X).toReal) (wpProbability G g n) ∧
          (∫⁻ X, f X ∂wpProbability G g n) ≤
            T.coefficient o * (ENNReal.ofReal (volumeModel P g n))⁻¹ *
              ENNReal.ofReal (cutCuspVolume P D * (C^(D.genus c)*u^2)) := by
  obtain ⟨B,hB,hLength⟩ := penaltyLengthFactor_upper
  refine ⟨B^3,one_le_pow₀ hB,?_⟩
  intro g n r hg hn hr h₂ o c hRoot hcomp hpositive u hu
  dsimp only
  let D := T.cut o
  let d := (reducedCutComplexity D c).toNat
  let h := D.genus c
  let L := 4*Real.pi*u*(d:ℝ)
  let f := T.orbitSum o (sumLengthTest r L)
  have hh : 1 ≤ h := (actual_small_boundary_rows T o c hr h₂ hRoot hcomp hpositive).1
  have hd : d ≤ 2*h+r := by
    have hdRaw : reducedCutComplexity D c = 2*(h:ℤ)-2+r := by
      rw [reducedCutComplexity,degree_of_one_incidence D c hRoot]
    dsimp only [d]
    rw [hdRaw]
    omega
  have hu₀ : 0 ≤ u := hu.1
  have hU₂ : 0 ≤ u^2 ∧ u^2 ≤ 1 := ⟨sq_nonneg _,by
    simpa using pow_le_pow_left₀ hu₀ hu.2 2⟩
  have hlen : penaltyLengthFactor r d u ≤ (B^3)^h*u^2 := by
    apply (hLength h r d hd u hu).trans
    apply mul_le_mul _ _ (pow_nonneg hU₂.1 _) (pow_nonneg (pow_nonneg (zero_le_one.trans hB) _) _)
    · rw [←pow_mul]
      exact pow_le_pow_right₀ hB (by omega)
    · simpa only [pow_one] using pow_le_pow_of_le_one hU₂.1 hU₂.2 hr
  have hBdy (j : Fin D.components) : 1 ≤ D.boundaryCount j :=
    CutGraphData.boundaryCount_pos D hr (T.cut_connected o) j
  have hD₀ : 0 ≤ cutCuspVolume P D := cutCuspVolume_nonneg P D hBdy
  have hSt : Stable g n := by unfold Stable;omega
  have h11 : (g,n) ≠ (1,1) := by
    intro e
    have he := congrArg Prod.fst e
    omega
  have h20 : (g,n) ≠ (2,0) := by
    intro e
    have he := congrArg Prod.fst e
    omega
  have hvol : 0 < volumeModel P g n := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hSt]
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hSt hn
  have hM : G.wpMeasure g n (fun _ => 0) univ=ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hSt]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hSt (by simp))).symm
  have hint :
      (∫⁻ X, f X ∂wpProbability G g n) ≤
        T.coefficient o * (ENNReal.ofReal (volumeModel P g n))⁻¹ *
          ENNReal.ofReal (cutCuspVolume P D * ((B^3)^h*u^2)) := by
    dsimp only [f,wpProbability]
    rw [lintegral_smul_measure,hM,MI.orbit_integral o hSt h11 h20 _ (sumLengthTest_measurable r L)]
    rw [smul_eq_mul,←mul_assoc,mul_comm (ENNReal.ofReal (volumeModel P g n))⁻¹ (T.coefficient o)]
    apply mul_le_mul' le_rfl
    exact (actual_cusp_penalty_length T o hr d u hu₀).trans
      (ENNReal.ofReal_le_ofReal ((by unfold penaltyLengthFactor L; ring :
        cutCuspVolume P D*Real.exp L*L^(2*r)/((2*r).factorial:ℝ) =
          cutCuspVolume P D*penaltyLengthFactor r d u).le.trans
            (mul_le_mul_of_nonneg_left hlen hD₀)))
  refine ⟨?_,hint⟩
  apply integrable_toReal_of_lintegral_ne_top
    (MI.orbitSum_measurable o _ (sumLengthTest_measurable r L)).aemeasurable
  apply ne_top_of_le_ne_top _ hint
  apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
  exact ENNReal.mul_ne_top ((cut_orbit_coefficient_le_one T o).trans_lt ENNReal.one_lt_top).ne
    (ENNReal.inv_ne_top.mpr ((ENNReal.ofReal_pos.mpr hvol).ne'))

end WP.V5.DenseGeometry
