import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionBridgeRadiusMinimum
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Prod

/-! A fixed sign gives a null coincidence fiber for an independent
atomless displacement and the compact radial minimum. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Set

namespace WP.V5.Brownian.TangentCoding

variable {J : Type} [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [SecondCountableTopology J] [LocallyCompactSpace J]

private def minimumCoincidence (i : Fin 3) (σ r : ℝ) :
    Set ((ℝ × (Fin 3 → C(J, ℝ))) × ℝ) :=
  {p | shiftedBridgeRadiusMin p.1.2 i p.2 = p.1.1 ∧ ∀ x : J, r ≤ σ * (p.1.2 i x + p.2)}

private theorem measurableSet_minimumCoincidence (i : Fin 3) (σ r : ℝ) :
    MeasurableSet (minimumCoincidence (J := J) i σ r) := by
  let D := (ℝ × (Fin 3 → C(J, ℝ))) × ℝ
  have hProj : Measurable (fun p : D => (p.1.2, p.2)) := by dsimp [D]; fun_prop
  let F (p : (Fin 3 → C(J, ℝ)) × ℝ) := shiftedBridgeRadiusMin p.1 i p.2
  have hFm : Measurable F := measurable_shiftedBridgeRadiusMin i
  have hF : Measurable (F ∘ fun p : D => (p.1.2, p.2)) := hFm.comp hProj
  have hSign : MeasurableSet {p : D | ∀ x : J, r ≤ σ * (p.1.2 i x + p.2)} := by
    have hEq : {p : D | ∀ x : J, r ≤ σ * (p.1.2 i x + p.2)} =
        ⋂ x : J, {p : D | r ≤ σ * (p.1.2 i x + p.2)} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
    have hClosed (x : J) : IsClosed {p : D | r ≤ σ * (p.1.2 i x + p.2)} :=
      isClosed_le continuous_const (continuous_const.mul
        (((continuous_eval_const x).comp
          ((continuous_apply i).comp (continuous_snd.comp continuous_fst))).add continuous_snd))
    exact hEq.symm ▸ (isClosed_iInter hClosed).measurableSet
  exact (measurableSet_eq_fun hF (measurable_fst.comp measurable_fst)).inter hSign

/-- The minimum on the moved interval cannot coincide with a fixed
reference value on a sign-restricted atomless displacement fiber. -/
theorem ae_shiftedBridgeRadiusMin_ne_of_indep
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → ℝ) (D : Ω → ℝ × (Fin 3 → C(J, ℝ)))
    (ha : Measurable a) (hD : Measurable D) (hInd : IndepFun a D μ)
    [NullSingletonClass (μ.map a)]
    (i : Fin 3) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂μ, (∀ x : J, r ≤ σ * ((D w).2 i x + a w)) →
      shiftedBridgeRadiusMin (D w).2 i (a w) ≠ (D w).1 := by
  let S := minimumCoincidence (J := J) i σ r
  have hS : MeasurableSet S := measurableSet_minimumCoincidence i σ r
  have hFiber (p : ℝ × (Fin 3 → C(J, ℝ))) : (μ.map a) (Prod.mk p ⁻¹' S) = 0 := by
    apply Set.Subsingleton.measure_zero
    intro s hs t ht
    have he : shiftedBridgeRadiusMin p.2 i s = shiftedBridgeRadiusMin p.2 i t :=
      hs.1.trans ht.1.symm
    rcases hσ with hσ | hσ
    · have hPos (z : ℝ) (hz : z ∈ Prod.mk p ⁻¹' S) : ∀ x, 0 < p.2 i x + z := by
        intro x
        exact hr.trans_le (by simpa only [hσ, one_mul] using hz.2 x)
      exact (shiftedBridgeRadiusMin_strictMonoOn_pos p.2 i).injOn (hPos s hs) (hPos t ht) he
    · have hNeg (z : ℝ) (hz : z ∈ Prod.mk p ⁻¹' S) : ∀ x, p.2 i x + z < 0 := by
        intro x
        have hz' := hr.trans_le (by simpa only [hσ, neg_one_mul] using hz.2 x)
        linarith
      exact (shiftedBridgeRadiusMin_strictAntiOn_neg p.2 i).injOn (hNeg s hs) (hNeg t ht) he
  have hmeasure : μ ((fun w => (D w, a w)) ⁻¹' S) = 0 := by
    rw [← Measure.map_apply (hD.prodMk ha) hS,
      hInd.symm.map_prod_eq_prod_map_map hD.aemeasurable ha.aemeasurable,
      Measure.prod_apply hS]
    simp only [hFiber, lintegral_zero]
  apply ae_iff.mpr
  have hEq : {w | ¬ ((∀ x : J, r ≤ σ * ((D w).2 i x + a w)) →
      shiftedBridgeRadiusMin (D w).2 i (a w) ≠ (D w).1)} =
      (fun w => (D w, a w)) ⁻¹' S := by
    ext w
    simp [S, minimumCoincidence, and_comm]
  rw [hEq]
  exact hmeasure

end WP.V5.Brownian.TangentCoding
