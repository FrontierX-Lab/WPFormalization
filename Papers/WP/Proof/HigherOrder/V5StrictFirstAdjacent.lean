import Papers.WP.Proof.HigherOrder.V5StrictFiniteDataInduction
noncomputable section
namespace WP.HigherOrder.V5.StrictFiniteData
open Set WP.HigherOrder.KernelFiniteData WP.HigherOrder.JointBoundary

lemma strict_first_adjacent_joint (P : PsiTheory) (J k m : ℕ) (hJ : k+1 ≤ J) :
    ∃ Q : (Fin (m+1) → Option (Fin (strictCutoff (k+1)+1))) →
        MvPolynomial (Fin (m+1)) (DataPolynomial J),
      (∀ σ, (Q σ).totalDegree ≤ 2*(k+1)-1) ∧
      ∀ Y ∈ Icc (0:ℝ) y₀, ∀ d : Fin (m+1) → ℕ,
        adjacentCoefficient P Y (formalHierarchyJet P Y) (k+1) 0 (List.ofFn d) =
          MvPolynomial.eval₂ (dataEval J Y).toRingHom (fun i => (d i:ℝ))
            (Q (classify (m+1) (strictCutoff (k+1)) d)) := by
  let hprev : ∀ i<k+1, FiniteDataStage P J i :=
    fun i hi => canonical_finite_data_stage P J i (by omega)
  let F := oldProfileFrame P J k hprev
  let Cold := oldCuspData P J k hprev
  let Gold := oldGenusData P J k hprev
  have hcold : ∀ p ≥ 1, ∀ i < k + 1, ∀ Y ∈ Icc (0 : ℝ) y₀,
      cuspCoefficient P Y p i = (dataEval J Y).toRingHom (Cold p i) := by
    intro p hp i hi Y hY
    simpa only [Cold, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
      oldCuspData_eval P J k hprev p hp i hi Y hY
  have hgold : ∀ p ≥ 1, ∀ i < k + 1, ∀ Y ∈ Icc (0 : ℝ) y₀,
      genusCoefficient P Y p i = (dataEval J Y).toRingHom (Gold p i) := by
    intro p hp i hi Y hY
    simpa only [Gold, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
      oldGenusData_eval P J k hprev p hp i hi Y hY
  obtain ⟨Q, hdegree, hactual⟩ := actual_first_adjacent_joint_recipe P m (k+1)
      (strictCutoff k) (strictCutoff (k + 1)) (2 * k)
      (strictCutoff_handle k) (strictCutoff_separating k) F
      (fun q i hi σ => oldProfileFrame_degree P J k hprev q i hi σ)
      (fun Y => (dataEval J Y).toRingHom)
      (fun q i hi Y hY d => oldProfileFrame_eval P J k hprev q i hi Y hY d)
      (dataArea J) Cold Gold
      (by intro Y hY; simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using dataArea_eval J Y)
      hcold hgold (thetaDataMap J (k + 1) hJ) (fun Y hY => thetaDataMap_eval J (k + 1) hJ Y)
      (dataWeightMoment J) (dataWeightCoefficient J)
      (by
        intro Y hY j hj
        simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
          dataWeightMoment_hasSum J j (by omega) Y hY)
      (by
        intro Y hY l hl
        have hb : l ≤ boundaryCutoff J := ((show l ≤ strictCutoff (k + 1) by omega).trans
          (strictCutoff_mono hJ)).trans (Nat.sub_le _ _)
        simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
          (dataWeightCoefficient_eval J l hb Y).symm)
  refine ⟨Q, ?_, hactual⟩
  intro σ
  exact (hdegree σ).trans_eq (by omega)
end WP.HigherOrder.V5.StrictFiniteData
