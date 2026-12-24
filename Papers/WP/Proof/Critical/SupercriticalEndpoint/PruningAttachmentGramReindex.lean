import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentGram

/-! Independence of the finite attachment Gram norm under edge indexing and orientation. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace WP.V5.Stage1.PruningAttachment

variable {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']

private def signedCoordinates (e : I' ≃ I) (s : I' → ℝ)
    (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ I' :=
  WithLp.toLp 2 (fun i => s i * x (e i))

private theorem signed_coordinates_norm (e : I' ≃ I) (s : I' → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (x : EuclideanSpace ℝ I) :
    ‖signedCoordinates e s x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change (∑ i : I', (s i * x (e i)) ^ 2) = ∑ j : I, x j ^ 2
  simp only [mul_pow, hs, one_mul]
  exact Fintype.sum_equiv e (fun i => x (e i) ^ 2) (fun j => x j ^ 2) (fun _ => rfl)

omit [Fintype I] [Fintype I'] in
private theorem signed_coordinates_surjective (e : I' ≃ I) (s : I' → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) : Function.Surjective (signedCoordinates e s) := by
  intro y
  refine ⟨signedCoordinates e.symm (fun j => s (e.symm j)) y, ?_⟩
  ext i
  change s i * (s (e.symm (e i)) * y (e.symm (e i))) = y i
  simp only [e.symm_apply_apply, ← mul_assoc, ← pow_two, hs, one_mul]

private theorem opNorm_eq_of_signed_coordinates
    (e : I' ≃ I) (s : I' → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (A : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (B : EuclideanSpace ℝ I' →L[ℝ] EuclideanSpace ℝ I')
    (h : ∀ x, B (signedCoordinates e s x) = signedCoordinates e s (A x)) :
    ‖B‖ = ‖A‖ := by
  apply le_antisymm
  · apply B.opNorm_le_bound (norm_nonneg _)
    intro y
    obtain ⟨x, rfl⟩ := signed_coordinates_surjective e s hs y
    rw [h, signed_coordinates_norm e s hs, signed_coordinates_norm e s hs]
    exact A.le_opNorm _
  · apply A.opNorm_le_bound (norm_nonneg _)
    intro x
    simpa only [h, signed_coordinates_norm e s hs] using B.le_opNorm (signedCoordinates e s x)

/-- Reindex either set of edges and reverse any selected orientations.
The retained coordinates undergo a signed isometry, while the two signs
of every high-edge coefficient cancel inside the Gram matrix. -/
theorem scaledAttachmentGram_opNorm_signed_reindex [DecidableEq I] [DecidableEq I']
    (ei : I' ≃ I) (ej : J' ≃ J) (s : I' → ℝ) (t : J' → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (ht : ∀ j, t j ^ 2 = 1)
    (κ : I → ℝ) (κHigh : J → ℝ) (β : I → J → ℝ) :
    ‖(Matrix.toEuclideanLin (scaledAttachmentGram (κ ∘ ei) (κHigh ∘ ej)
        (fun i j => s i * t j * β (ei i) (ej j)))).toContinuousLinearMap‖ =
      ‖(Matrix.toEuclideanLin (scaledAttachmentGram κ κHigh β)).toContinuousLinearMap‖ := by
  let A := scaledAttachmentGram κ κHigh β
  let B := scaledAttachmentGram (κ ∘ ei) (κHigh ∘ ej)
    (fun i j => s i * t j * β (ei i) (ej j))
  have hB (i k : I') : B i k = s i * s k * A (ei i) (ei k) := by
    have hsum :
        (∑ j : J', (s i * t j * β (ei i) (ej j)) * (s k * t j * β (ei k) (ej j)) /
          κHigh (ej j)) = (s i * s k) * ∑ j : J, β (ei i) j * β (ei k) j / κHigh j := by
      calc
        _ = (s i * s k) * ∑ j : J', β (ei i) (ej j) * β (ei k) (ej j) / κHigh (ej j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          calc
            _ = t j ^ 2 * ((s i * s k) * (β (ei i) (ej j) * β (ei k) (ej j) / κHigh (ej j))) := by
              ring
            _ = _ := by rw [ht, one_mul]
        _ = _ := by
          congr 1
          exact Fintype.sum_equiv ej _ _ (fun _ => rfl)
    dsimp only [A, B, scaledAttachmentGram, Function.comp_apply]
    rw [hsum]
    ring
  apply opNorm_eq_of_signed_coordinates ei s hs
  intro x
  ext i
  change (∑ k : I', B i k * (s k * x (ei k))) = s i * ∑ k : I, A (ei i) k * x k
  calc
    _ = s i * ∑ k : I', A (ei i) (ei k) * x (ei k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hB]
      calc
        _ = s k ^ 2 * (s i * (A (ei i) (ei k) * x (ei k))) := by ring
        _ = _ := by rw [hs, one_mul]
    _ = _ := by
      congr 1
      exact Fintype.sum_equiv ei _ _ (fun _ => rfl)

end WP.V5.Stage1.PruningAttachment
