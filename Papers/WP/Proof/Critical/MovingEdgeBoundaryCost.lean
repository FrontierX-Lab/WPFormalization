import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.LengthSimplex
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsIntegrals

/-! The exact old/new boundary cost for the conditional witness integral
in (K.10), with the original marked complement in the denominator. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.MovingEdgeBoundaryCost

open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry.LengthSimplex
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation
open Filter Set MeasureTheory
open scoped BigOperators ENNReal

universe u v

variable {N ν : ℕ} (D : MulticurveCutData N ν)

/-- The component lengths remember the same old marked labels and both
oriented sides of every newly cut edge. -/
def markedLengths (s : Fin N → ℝ) (x : Fin ν → ℝ) (c : Fin D.components) :
    Fin (D.boundaryCount c) → ℝ := fun i =>
  match (Fintype.equivFin (D.Boundary c)).symm i with
  | Sum.inl j => s j.val
  | Sum.inr e => x e.val.1

private lemma markedLengths_nonneg (s : Fin N → ℝ) (x : Fin ν → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hx : ∀ e, 0 ≤ x e) (c : Fin D.components) :
    ∀ i, 0 ≤ markedLengths D s x c i := by
  intro i
  unfold markedLengths
  split
  · exact hs _
  · exact hx _

private lemma markedLengths_continuous (s : Fin N → ℝ) (c : Fin D.components) :
    Continuous (fun x : Fin ν → ℝ => markedLengths D s x c) := by
  apply continuous_pi
  intro i
  unfold markedLengths
  split <;> fun_prop

private theorem markedLengths_sum (s : Fin N → ℝ) (x : Fin ν → ℝ) :
    (∑ c, ∑ i, markedLengths D s x c i) = (∑ j, s j) + 2*(∑ e, x e) := by
  let L : (Fin N ⊕ (Fin ν × Fin 2)) → ℝ := Sum.elim s (fun e => x e.1)
  calc
    _ = ∑ c : Fin D.components, ∑ b : D.Boundary c,
        L (D.totalBoundaryEquiv ⟨c,b⟩) := by
      apply Finset.sum_congr rfl
      intro c _
      apply Fintype.sum_equiv (Fintype.equivFin (D.Boundary c)).symm
      intro i
      unfold markedLengths
      cases (Fintype.equivFin (D.Boundary c)).symm i <;> rfl
    _ = ∑ p : (Σ c, D.Boundary c), L (D.totalBoundaryEquiv p) :=
      (Fintype.sum_sigma (fun p : (Σ c, D.Boundary c) => L (D.totalBoundaryEquiv p))).symm
    _ = ∑ b : (Fin N ⊕ (Fin ν × Fin 2)), L b :=
      Fintype.sum_equiv D.totalBoundaryEquiv _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp only [L,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_ofNat,Finset.mul_sum]

/-- The volume ratio charges every old geodesic once and every newly cut
edge twice, including loops, with no metric-disjointness assumption. -/
theorem moving_edge_marked_volume_cost {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g : ℕ)
    (hg : Stable g N) (hstable : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (s : Fin N → ℝ) (hs : ∀ j, 0 ≤ s j)
    (x : Fin ν → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (∏ c, wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D s x c)) /
        wpVolume G g N s ≤
      Real.exp ((∑ j, s j)/2+(∑ e, x e)) *
        ((∏ c, cuspVolume G (D.genus c) (D.boundaryCount c))/cuspVolume G g N) := by
  let W := ∏ c, cuspVolume G (D.genus c) (D.boundaryCount c)
  let M := Real.exp ((∑ j, s j)/2+(∑ e, x e))
  let V := ∏ c, wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D s x c)
  have hW : 0 ≤ W := Finset.prod_nonneg (fun c _ => ENNReal.toReal_nonneg)
  have hEach (c : Fin D.components) :
      wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D s x c) ≤
      Real.exp ((∑ i, markedLengths D s x c i)/2)*cuspVolume G (D.genus c) (D.boundaryCount c) := by
    by_cases h : D.boundaryCount c = 0
    · have he : markedLengths D s x c = 0 := by
        funext j
        have hj : (j:ℕ) < 0 := by simpa only [h] using j.isLt
        exact (Nat.not_lt_zero _ hj).elim
      rw [he]
      simp [cuspVolume]
      exact le_rfl
    · have hc := actual_cusp_volume_positive P G (D.genus c) (D.boundaryCount c)
        (hstable c) (by omega)
      exact (div_le_iff₀ hc).mp (geometric_boundary_majorant_nonempty P G
        (D.genus c) (D.boundaryCount c) (hstable c) (by omega) _ (markedLengths_nonneg D s x hs hx c)).2.2
  have hV : V ≤ M*W := by
    refine (Finset.prod_le_prod₀ (fun c _ => ENNReal.toReal_nonneg) (fun c _ => hEach c)).trans_eq ?_
    rw [Finset.prod_mul_distrib,←Real.exp_sum,←Finset.sum_div,markedLengths_sum]
    dsimp only [M,W]
    congr 2
    ring
  rw [←mul_div_assoc]
  by_cases hN : N = 0
  · subst N
    have h0 : s = 0 := Subsingleton.elim _ _
    have hEq : wpVolume G g 0 s = cuspVolume G g 0 := by
      rw [h0]
      rfl
    change V/wpVolume G g 0 s ≤ M*W/cuspVolume G g 0
    rw [hEq]
    exact div_le_div_of_nonneg_right hV ENNReal.toReal_nonneg
  have hV₀ := actual_cusp_volume_positive P G g N hg (by omega)
  have hLower : cuspVolume G g N ≤ wpVolume G g N s := by
    simpa only [one_mul] using (le_div_iff₀ hV₀).mp
      (geometric_boundary_majorant_nonempty P G g N hg (by omega) s hs).1
  exact (div_le_div_of_nonneg_right hV (hV₀.le.trans hLower)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hW) hV₀ hLower)

/-- Equation (K.10) for the actual conditional WP boundary integral.
The bound uses the literal simplex in the new physical edge lengths. -/
theorem moving_edge_boundary_cost_K10 {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g r : ℕ) (hr : r ≤ N)
    (hg : Stable g N) (hstable : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (s : Fin r → ℝ) (S B : ℝ) (_hS : 0 ≤ S) (hB : 0 ≤ B) (hs : ∀ i, s i ∈ Icc 0 S) :
    let old := activeBoundaryLengths hr s
    (∫ x : Fin ν → ℝ in simplex ν B,
      ((∏ c, wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D old x c)) /
        wpVolume G g N old) * ∏ e, x e) ≤
        (Real.exp (r*S/2+B)*(1+B)^(2*ν)) *
          ((∏ c, cuspVolume G (D.genus c) (D.boundaryCount c))/cuspVolume G g N) := by
  dsimp only
  let old := activeBoundaryLengths hr s
  let W := (∏ c, cuspVolume G (D.genus c) (D.boundaryCount c))/cuspVolume G g N
  let U := Real.exp (r*S/2+B)*W
  let f (x : Fin ν → ℝ) :=
    ((∏ c, wpVolume G (D.genus c) (D.boundaryCount c) (markedLengths D old x c)) /
      wpVolume G g N old) * ∏ e, x e
  let F (x : Fin ν → ℝ) :=
    ((∏ c, boundaryVolumeModel P (D.genus c) (D.boundaryCount c) (markedLengths D old x c)) /
      wpVolume G g N old) * ∏ e, x e
  have hOld : ∀ j, 0 ≤ old j := activeBoundaryLengths_nonneg hr s (fun i => (hs i).1)
  have hAgree : EqOn f F (simplex ν B) := by
    intro x hx
    dsimp only [f,F]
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
  have hf : IntegrableOn f (simplex ν B) := (integrableOn_congr_fun hAgree (simplex_measurable ν B)).mpr
    (hF.continuousOn.integrableOn_compact (simplex_compact ν B))
  have hU : 0 ≤ U := by
    dsimp only [U,W]
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg
      (Finset.prod_nonneg (fun c _ => ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg)
  have hP : Continuous (fun x : Fin ν → ℝ => ∏ i, x i) := by fun_prop
  have hInt : IntegrableOn (fun x : Fin ν → ℝ => U * ∏ i, x i) (simplex ν B) :=
    (continuous_const.mul hP).continuousOn.integrableOn_compact (simplex_compact ν B)
  have hSsum : (∑ j, old j) ≤ (r:ℝ)*S := by
    rw [activeBoundaryLengths_sum hr]
    calc
      _ ≤ ∑ _ : Fin r, S := Finset.sum_le_sum (fun j _ => (hs j).2)
      _ = _ := by simp
  have hMoment : (∫ x : Fin ν → ℝ in simplex ν B, ∏ i, x i) =
      B^(2*ν)/((2*ν).factorial:ℝ) := by
    by_cases hν : 1 ≤ ν
    · exact simplex_moment ν hν B hB
    · have h0 : ν = 0 := by omega
      subst ν
      have hAll : simplex 0 B = univ := by ext x; simp [simplex,hB]
      rw [hAll,Measure.volume_pi_eq_dirac (fun i : Fin 0 => i.elim0)]
      simp
  change (∫ x in simplex ν B, f x) ≤ _
  calc
    _ ≤ ∫ x in simplex ν B, U*∏ e, x e := by
      apply setIntegral_mono_on hf hInt (simplex_measurable ν B)
      intro x hx
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun e _ => hx.1 e))
      refine (moving_edge_marked_volume_cost D G g hg hstable old hOld x hx.1).trans ?_
      have hArg : (∑ j, old j)/2 + (∑ e, x e) ≤ r*S/2+B := by linarith [hx.2]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hArg)
        (div_nonneg (Finset.prod_nonneg (fun c _ => ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg)
    _ = U*(B^(2*ν)/((2*ν).factorial:ℝ)) := by rw [integral_const_mul,hMoment]
    _ ≤ U*(1+B)^(2*ν) := by
      apply mul_le_mul_of_nonneg_left _ hU
      exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (2*ν))).trans
        (pow_le_pow_left₀ hB (by linarith) _)
    _ = _ := by dsimp only [U,W]; ring

end WP.V5.Stage1.MovingEdgeBoundaryCost
