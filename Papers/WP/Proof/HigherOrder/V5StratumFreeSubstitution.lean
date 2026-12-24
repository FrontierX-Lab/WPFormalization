import Papers.WP.Proof.HigherOrder.BoundaryCoordinatePullback
import Mathlib.Algebra.MvPolynomial.Monad
noncomputable section
namespace WP.HigherOrder.V5.StrictFiniteData
open WP.HigherOrder.JointBoundary
variable {p b : ℕ} {R : Type*} [CommRing R] [Nontrivial R] [Algebra ℚ R]

def freezeVariable (σ : Fin p → Option (Fin b)) (i : Fin p) : MvPolynomial (Fin p) R :=
  match σ i with
  | none => MvPolynomial.X i
  | some a => MvPolynomial.C (a.val : R)

def freezePolynomial (σ : Fin p → Option (Fin b)) (F : MvPolynomial (Fin p) R) :
    MvPolynomial (Fin p) R := F.eval₂ MvPolynomial.C (freezeVariable σ)

omit [Nontrivial R] in
lemma freezePolynomial_degree (σ : Fin p → Option (Fin b)) (F : MvPolynomial (Fin p) R) :
    (freezePolynomial σ F).totalDegree ≤ F.totalDegree := by
  apply linear_mv_substitution_degree
  intro i
  cases h : σ i with
  | none => simpa only [freezeVariable,h] using variable_degree_le_one (R := R) i
  | some a =>
    simp only [freezeVariable,h]
    change (MvPolynomial.C (a.val:R) : MvPolynomial (Fin p) R).totalDegree ≤ 1
    rw [MvPolynomial.totalDegree_C]
    omega

omit [Algebra ℚ R] in
lemma freezePolynomial_free (σ : Fin p → Option (Fin b)) (F : MvPolynomial (Fin p) R)
    (i : Fin p) (hi : σ i ≠ none) : i ∉ (freezePolynomial σ F).vars := by
  intro h
  have hh : i ∈ (MvPolynomial.bind₁ (freezeVariable σ) F).vars := h
  obtain ⟨j,-,hj⟩ := MvPolynomial.mem_vars_bind₁ _ _ hh
  cases hs : σ j with
  | some a =>
    simp only [freezeVariable,hs] at hj
    change i ∈ (MvPolynomial.C (a.val:R) : MvPolynomial (Fin p) R).vars at hj
    rw [MvPolynomial.vars_C] at hj
    exact Finset.notMem_empty i hj
  | none =>
    have he : i=j := by simpa only [freezeVariable,hs,MvPolynomial.vars_X,Finset.mem_singleton] using hj
    subst j
    exact hi hs

omit [Algebra ℚ R] [Nontrivial R] in
lemma freezePolynomial_eval (σ : Fin p → Option (Fin b)) (F : MvPolynomial (Fin p) R)
    (φ : R →+* ℝ) (d : Fin p → ℕ)
    (hσ : ∀ i a, σ i=some a → d i=a.val) :
    MvPolynomial.eval₂ φ (fun i => (d i:ℝ)) (freezePolynomial σ F) =
      MvPolynomial.eval₂ φ (fun i => (d i:ℝ)) F := by
  let ψ : MvPolynomial (Fin p) R →+* ℝ := MvPolynomial.eval₂Hom φ (fun i => (d i:ℝ))
  have he := MvPolynomial.eval₂_comp_left ψ MvPolynomial.C (freezeVariable σ) F
  have hc : ψ.comp MvPolynomial.C=φ := by ext x; simp [ψ]
  have hx : (ψ ∘ freezeVariable σ)=(fun i => (d i:ℝ)) := by
    funext i
    cases hs : σ i with
    | none => simp [freezeVariable,hs,ψ]
    | some a => simp [freezeVariable,hs,ψ,hσ i a hs]
  change ψ (F.eval₂ MvPolynomial.C _) = _
  simpa only [hc,hx] using he
end WP.HigherOrder.V5.StrictFiniteData
