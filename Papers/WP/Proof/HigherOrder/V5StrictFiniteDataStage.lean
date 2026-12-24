import Papers.WP.Proof.HigherOrder.FiniteDataInduction
/-! The source strict threshold b_K is represented by inclusive b_K-1 at every
positive order. The zero stage is constant, so its inclusive cutoff0 is harmless.
All primitive data remain the actual native finite Index J (b_J) ring. -/
noncomputable section
namespace WP.HigherOrder.V5.StrictFiniteData
open Set WP.HigherOrder.KernelFiniteData WP.HigherOrder.JointBoundary

def strictCutoff (k : ℕ) : ℕ := boundaryCutoff k - 1

lemma strictCutoff_mono : Monotone strictCutoff := by
  intro a b hab
  exact Nat.sub_le_sub_right (boundaryCutoff_mono hab) 1

lemma strictCutoff_handle (k : ℕ) : 2*strictCutoff k+2 ≤ strictCutoff (k+1) := by
  dsimp only [strictCutoff]
  rw [boundaryCutoff]
  omega

lemma strictCutoff_separating (k : ℕ) :
    strictCutoff k+(3*(k+1))/2+2 ≤ strictCutoff (k+1) := by
  dsimp only [strictCutoff]
  rw [boundaryCutoff]
  omega

lemma strictCutoff_add_one {k : ℕ} (hk : 1 ≤ k) : strictCutoff k+1=boundaryCutoff k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  dsimp only [strictCutoff]
  rw [boundaryCutoff]
  omega

def FiniteDataStage (P : PsiTheory) (J k : ℕ) : Prop :=
  ∃ F : ∀ q : ℕ, (Fin (q + 1) → Option (Fin (strictCutoff k + 1))) →
      MvPolynomial (Fin (q + 1)) (DataPolynomial J),
  ∃ c g : ℕ → DataPolynomial J,
    (∀ q σ, (F q σ).totalDegree ≤ 2 * k) ∧
    (∀ q, ∀ Y ∈ Icc (0 : ℝ) y₀, ∀ d : Fin (q + 1) → ℕ,
      profileCoefficient P Y (List.ofFn d) k =
        MvPolynomial.eval₂ (dataEval J Y).toRingHom (fun i => (d i : ℝ))
          (F q (classify (q + 1) (strictCutoff k) d))) ∧
    (∀ p ≥ 1, ∀ Y ∈ Icc (0 : ℝ) y₀, cuspCoefficient P Y p k = dataEval J Y (c p)) ∧
    (∀ p ≥ 1, ∀ Y ∈ Icc (0 : ℝ) y₀, genusCoefficient P Y p k = dataEval J Y (g p))

lemma finiteDataStage_zero (P : PsiTheory) (J : ℕ) : FiniteDataStage P J 0 := by
  refine ⟨fun _ _ => 1, fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro q σ
    simp
  · intro q Y hY d
    simp only [profileCoefficient_zero, MvPolynomial.eval₂_one]
  · intro p hp Y hY
    simp only [cuspCoefficient_zero, map_one]
  · intro p hp Y hY
    simp only [genusCoefficient_zero, map_one]
end WP.HigherOrder.V5.StrictFiniteData
