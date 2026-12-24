import Papers.WP.Proof.HigherOrder.V5StrictFirstAdjacent
import Papers.WP.Proof.HigherOrder.PathPivotProjection
import Papers.WP.Proof.HigherOrder.TriangularLocality
noncomputable section
namespace WP.HigherOrder.V5.StrictFiniteData
open Set WP.HigherOrder.KernelFiniteData WP.HigherOrder.JointBoundary

def pivotProjection {m : ℕ} (i : Fin (m+1)) : Fin (m+1) → Option (Fin (m+1)) :=
  Fin.cases (some i) (fun j => some (i.succAbove j))

lemma pivotProjection_list {m : ℕ} (i : Fin (m+1)) (d : Fin (m+1) → ℕ) :
    List.ofFn (projectNat (pivotProjection i) d) = d i :: (List.ofFn d).eraseIdx i.val := by
  rw [List.ofFn_succ,←eraseIdx_ofFn_eq d i]
  rfl

lemma adjacent_pivot_project (P : PsiTheory) (Y : ℝ) (F : HierarchyJet) (K : ℕ)
    {m : ℕ} (i : Fin (m+1)) (d : Fin (m+1) → ℕ) :
    adjacentCoefficient P Y F K i.val (List.ofFn d) =
      adjacentCoefficient P Y F K 0 (List.ofFn (projectNat (pivotProjection i) d)) := by
  rw [pivotProjection_list]
  unfold adjacentCoefficient
  have he : (List.ofFn d)[i.val]! = d i := by
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]
  rw [he]
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some,List.eraseIdx_cons_zero]

lemma strict_all_adjacent_joint (P : PsiTheory) (J k m : ℕ) (hJ : k+1 ≤ J) :
    ∃ Q : Fin (m+1) → (Fin (m+1) → Option (Fin (strictCutoff (k+1)+1))) →
        MvPolynomial (Fin (m+1)) (DataPolynomial J),
      (∀ i σ, (Q i σ).totalDegree ≤ 2*(k+1)-1) ∧
      ∀ Y ∈ Icc (0:ℝ) y₀, ∀ i : Fin (m+1), ∀ d : Fin (m+1) → ℕ,
        -adjacentCoefficient P Y (hierarchyJet P Y k) (k+1) i.val (List.ofFn d) =
          MvPolynomial.eval₂ (dataEval J Y).toRingHom (fun i => (d i:ℝ))
            (Q i (classify (m+1) (strictCutoff (k+1)) d)) := by
  obtain ⟨Q0,hdegree,hactual⟩ := strict_first_adjacent_joint P J k m hJ
  let Q := fun i σ => -(projectStratumPolynomial (strictCutoff (k+1)) (pivotProjection i) Q0 σ)
  refine ⟨Q,?_,?_⟩
  · intro i σ
    rw [show Q i σ = -projectStratumPolynomial _ _ _ _ from rfl,MvPolynomial.totalDegree_neg]
    exact projectStratumPolynomial_degree _ _ _ Q0 hdegree σ
  · intro Y hY i d
    have he := projectStratumPolynomial_actual_eval (strictCutoff (k+1)) (pivotProjection i) Q0
      (dataEval J Y).toRingHom
      (fun w => adjacentCoefficient P Y (formalHierarchyJet P Y) (k+1) 0 (List.ofFn w))
      (hactual Y hY) d
    have hmove := adjacent_pivot_project P Y (formalHierarchyJet P Y) (k+1) i d
    have hsame := adjacentCoefficient_coeff_congr P Y (formalHierarchyJet P Y) (hierarchyJet P Y k)
      (k+1) i.val (List.ofFn d)
      (fun a => formalProfile_stage_agree P Y a k)
      (fun a => formalCusp_stage_agree P Y a k)
      (fun a => formalGenus_stage_agree P Y a k)
    rw [show Q i (classify _ _ d) = -projectStratumPolynomial _ _ _ _ from rfl,MvPolynomial.eval₂_neg]
    exact congrArg Neg.neg (hsame.symm.trans (hmove.trans he))
end WP.HigherOrder.V5.StrictFiniteData
