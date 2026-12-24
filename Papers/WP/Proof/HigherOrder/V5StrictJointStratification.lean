import Papers.WP.Proof.HigherOrder.V5StrictAdjacentCoordinates
import Papers.WP.Proof.HigherOrder.V5StratumFreeSubstitution
import Papers.WP.Proof.HigherOrder.V5StrictPatternBridge
import Papers.WP.Proof.HigherOrder.V5FiniteDataUniformGrowth
noncomputable section
open Set
open scoped BigOperators
namespace WP.HigherOrder.V5.StrictFiniteData
open WP.HigherOrder.KernelFiniteData WP.HigherOrder.JointBoundary WP.V5.Task2.HigherOrder.Repr
theorem strict_joint_stratification_proved (P : PsiTheory) (p K : ℕ) (hp : 1 ≤ p) :
    ∃ N : ℕ,
    ∃ F : (Fin p → Option (Fin (strictBoundaryThreshold K))) → JointStratumPolynomial p K N,
    ∃ Q : Fin p → (Fin p → Option (Fin (strictBoundaryThreshold K))) →
      JointStratumPolynomial p K N,
    ∃ c g : MvPolynomial (KernelFiniteData.Index K N) ℝ,
      (∀ σ, (F σ).totalDegree ≤ 2*K ∧ UsesOnlyFreeCoordinates σ (F σ)) ∧
      (1 ≤ K → ∀ i σ,
        (Q i σ).totalDegree ≤ 2*K-1 ∧ UsesOnlyFreeCoordinates σ (Q i σ)) ∧
      (∀ Y ∈ Icc (0:ℝ) y₀, ∀ d : Fin p → ℕ,
        profileCoefficient P Y (List.ofFn d) K =
          MvPolynomial.eval₂ (MvPolynomial.eval (KernelFiniteData.value K N Y))
            (fun i => (d i:ℝ)) (F (strictThresholdPattern (strictBoundaryThreshold K) d))) ∧
      (1 ≤ K → ∀ Y ∈ Icc (0:ℝ) y₀, ∀ i : Fin p, ∀ d : Fin p → ℕ,
        stratifiedAdjacentSource P Y K i d =
          MvPolynomial.eval₂ (MvPolynomial.eval (KernelFiniteData.value K N Y))
            (fun i => (d i:ℝ)) (Q i (strictThresholdPattern (strictBoundaryThreshold K) d))) ∧
      (∀ Y ∈ Icc (0:ℝ) y₀,
        cuspCoefficient P Y p K = MvPolynomial.eval (KernelFiniteData.value K N Y) c ∧
        genusCoefficient P Y p K = MvPolynomial.eval (KernelFiniteData.value K N Y) g) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ Y ∈ Icc (0:ℝ) y₀, ∀ d : Fin p → ℕ,
        |profileCoefficient P Y (List.ofFn d) K| ≤ C*((∑ i, (d i:ℝ))+1)^(2*K)) := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  cases K with
  | zero =>
    refine ⟨0,fun _ => 1,fun _ _ => 0,1,1,?_,?_,?_,?_,?_,?_⟩
    · intro σ
      constructor
      · simp
      · intro i hi
        simp only [MvPolynomial.vars_one,Finset.notMem_empty,not_false_eq_true]
    · omega
    · intro Y hY d
      simp only [profileCoefficient_zero,MvPolynomial.eval₂_one]
    · omega
    · intro Y hY
      simp only [cuspCoefficient_zero,genusCoefficient_zero,map_one,and_self]
    · refine ⟨1,by norm_num,?_⟩
      intro Y hY d
      norm_num [profileCoefficient_zero]
  | succ k =>
    have hk : 1≤k+1 := by omega
    obtain ⟨F0,c,g,hdegree,hprofile,hc,hg⟩ := canonical_finite_data_stage P (k+1) (k+1) le_rfl
    obtain ⟨Q0,hqdegree,hqactual⟩ := strict_all_adjacent_joint P (k+1) k m le_rfl
    let F := fun σ => freezePolynomial σ (F0 m (inclusivePattern hk σ))
    let Q := fun i σ => freezePolynomial σ (Q0 i (inclusivePattern hk σ))
    have hFd (σ) : (F σ).totalDegree ≤ 2*(k+1) :=
      (freezePolynomial_degree _ _).trans (hdegree m _)
    have hFe : ∀ Y∈Icc (0:ℝ) y₀, ∀ d : Fin (m+1) → ℕ,
        profileCoefficient P Y (List.ofFn d) (k+1) =
          MvPolynomial.eval₂ (dataEval (k+1) Y).toRingHom (fun i => (d i:ℝ))
            (F (strictThresholdPattern (boundaryCutoff (k+1)) d)) := by
      intro Y hY d
      dsimp only [F]
      rw [freezePolynomial_eval _ _ _ d (strictThresholdPattern_value d),inclusivePattern_actual]
      exact hprofile m Y hY d
    refine ⟨boundaryCutoff (k+1),F,Q,c (m+1),g (m+1),?_,?_,?_,?_,?_,?_⟩
    · intro σ
      exact ⟨hFd σ,freezePolynomial_free _ _⟩
    · intro _ i σ
      exact ⟨(freezePolynomial_degree _ _).trans (hqdegree i _),freezePolynomial_free _ _⟩
    · intro Y hY d
      exact hFe Y hY d
    · intro _ Y hY i d
      change -adjacentCoefficient P Y (hierarchyJet P Y k) (k+1) i.val (List.ofFn d) = _
      dsimp only [Q]
      rw [freezePolynomial_eval _ _ _ d (strictThresholdPattern_value d),inclusivePattern_actual]
      exact hqactual Y hY i d
    · intro Y hY
      exact ⟨hc (m+1) (by omega) Y hY,hg (m+1) (by omega) Y hY⟩
    · obtain ⟨C,hC,hbound⟩ := joint_polynomial_uniform_growth (k+1) (boundaryCutoff (k+1)) (2*(k+1)) F hFd
      refine ⟨C,hC,?_⟩
      intro Y hY d
      rw [hFe Y hY d]
      exact hbound Y hY _ d
end WP.HigherOrder.V5.StrictFiniteData
