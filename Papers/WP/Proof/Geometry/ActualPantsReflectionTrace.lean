import Papers.WP.Proof.Geometry.ActualPantsReflectionChamber
import Papers.WP.Proof.Geometry.FiniteReflectionChamberDeck

/-! Literal reflection matrix products and the three prescribed traces in the
actual determinant-one deck group. -/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Matrix Topology
open Matrix Set

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain

private def semicircleMatrix (a R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  R⁻¹ • !![a, R ^ 2 - a ^ 2; 1, -a]

private theorem semicircleFrame_reflection_val (a R : ℝ) (hR : 0 < R) :
    (reflectionLift (semicircleFrame a R hR)).val = -semicircleMatrix a R := by
  change ((Matrix.SpecialLinearGroup.mapGL ℝ (semicircleFrame a R hR) *
    UpperHalfPlane.J) * Matrix.SpecialLinearGroup.mapGL ℝ (semicircleFrame a R hR)⁻¹).val = _
  rw [Units.val_mul, Units.val_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  change (semicircleFrame a R hR).val * !![(-1 : ℝ), 0; 0, 1] *
    (semicircleFrame a R hR)⁻¹.val = _
  unfold semicircleFrame
  rw [endpointFrame_inv_val]
  have hD : a + R - (a - R) = 2 * R := by ring
  have hFrame : (endpointFrame (a - R) (a + R) (by linarith)).val =
      !![(a + R) / (2 * R), a - R; 1 / (2 * R), 1] := by
    change !![(a + R) / (a + R - (a - R)), a - R; 1 / (a + R - (a - R)), 1] = _
    rw [hD]
  rw [hFrame, hD]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [semicircleMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hR.ne'] <;> ring

private theorem semicircleFrame_reversed_reflection_val (a R : ℝ) (hR : 0 < R) :
    (reflectionLift (semicircleFrame a R hR * Classification.quarterTurn)).val =
      semicircleMatrix a R := by
  have hq : (reflectionLift Classification.quarterTurn).val = -UpperHalfPlane.J.val := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ Classification.quarterTurn *
      UpperHalfPlane.J) * Matrix.SpecialLinearGroup.mapGL ℝ Classification.quarterTurn⁻¹).val = _
    rw [Units.val_mul, Units.val_mul, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change Classification.quarterTurn.val * !![(-1 : ℝ), 0; 0, 1] *
      Classification.quarterTurn⁻¹.val = _
    rw [Classification.quarterTurn_inv_val]
    change !![(0 : ℝ), -1; 1, 0] * !![(-1 : ℝ), 0; 0, 1] * !![(0 : ℝ), 1; -1, 0] = _
    change _ = -!![(-1 : ℝ), 0; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [reflectionLift_covariant (semicircleFrame a R hR) Classification.quarterTurn]
  rw [Units.val_mul, Units.val_mul, hq, Matrix.mul_neg, Matrix.neg_mul]
  change -(reflectionLift (semicircleFrame a R hR)).val = _
  rw [semicircleFrame_reflection_val, neg_neg]

/-- The three adjacent products in the actual chamber follow the order
inner–outer, inner–small, and small–outer. -/
def prescribedPantsMirrorPairs (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r) : Fin 3 → SL(2, ℝ) :=
  ![-semicircleReflectionPair 0 0 R₀ R₁ hR₀.ne' hR₁.ne',
    semicircleReflectionPair 0 x R₀ r hR₀.ne' hr.ne',
    -semicircleReflectionPair x 0 r R₁ hr.ne' hR₁.ne']

theorem prescribedPantsMirrorPairs_readout (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r) :
    let P := prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr
    let A := prescribedPantsMirrorPairs R₀ R₁ r x hR₀ hR₁ hr
    Matrix.SpecialLinearGroup.mapGL ℝ (A 0) = reflectionLift (P 0) * reflectionLift (P 1) ∧
    Matrix.SpecialLinearGroup.mapGL ℝ (A 1) = reflectionLift (P 0) * reflectionLift (P 2) ∧
    Matrix.SpecialLinearGroup.mapGL ℝ (A 2) = reflectionLift (P 2) * reflectionLift (P 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Units.ext
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Units.val_mul]
  · change (-semicircleReflectionPair 0 0 R₀ R₁ hR₀.ne' hR₁.ne').val =
      (reflectionLift (semicircleFrame 0 R₀ hR₀ * Classification.quarterTurn)).val *
      (reflectionLift (semicircleFrame 0 R₁ hR₁)).val
    rw [semicircleFrame_reversed_reflection_val, semicircleFrame_reflection_val, Matrix.mul_neg]
    rfl
  · change (semicircleReflectionPair 0 x R₀ r hR₀.ne' hr.ne').val =
      (reflectionLift (semicircleFrame 0 R₀ hR₀ * Classification.quarterTurn)).val *
      (reflectionLift (semicircleFrame x r hr * Classification.quarterTurn)).val
    rw [semicircleFrame_reversed_reflection_val, semicircleFrame_reversed_reflection_val]
    rfl
  · change (-semicircleReflectionPair x 0 r R₁ hr.ne' hR₁.ne').val =
      (reflectionLift (semicircleFrame x r hr * Classification.quarterTurn)).val *
      (reflectionLift (semicircleFrame 0 R₁ hR₁)).val
    rw [semicircleFrame_reversed_reflection_val, semicircleFrame_reflection_val, Matrix.mul_neg]
    rfl

/-- Positive prescribed lengths give the actual hyperbolic periods, and
a zero length gives a determinant-one trace of absolute value two. -/
theorem exists_prescribed_pants_mirror_deck (ell₀ ell₁ ell₂ : ℝ)
    (h₀ : 0 < ell₀) (h₁ : 0 ≤ ell₁) (h₂ : 0 ≤ ell₂) :
    ∃ (P : Fin 3 → SL(2, ℝ)) (o : ℍ) (A : Fin 3 → SL(2, ℝ)),
      ∃ ho : ∀ i, 0 < ((P i)⁻¹ • o).re,
      let L : Fin 3 → ℝ := ![ell₀, ell₁, ell₂]
      let Γ := finiteReflectionChamberEvenGroup P o ho
      (Pairwise fun i j =>
        Disjoint {z : ℍ | ((P i)⁻¹ • z).re ≤ 0} {z : ℍ | ((P j)⁻¹ • z).re ≤ 0}) ∧
      DiscreteTopology Γ ∧ IsCancelSMul Γ ℍ ∧ ProperSMul Γ ℍ ∧
      (∀ i, A i ∈ Γ) ∧ (∀ i, |Matrix.trace (A i).val| = 2 * Real.cosh (L i / 2)) ∧
      Matrix.SpecialLinearGroup.mapGL ℝ (A 0) = reflectionLift (P 0) * reflectionLift (P 1) ∧
      Matrix.SpecialLinearGroup.mapGL ℝ (A 1) = reflectionLift (P 0) * reflectionLift (P 2) ∧
      Matrix.SpecialLinearGroup.mapGL ℝ (A 2) = reflectionLift (P 2) * reflectionLift (P 1) := by
  obtain ⟨R₀, R₁, r, x, hR₀, hR₁, hr, hRing, hxInner, hxOuter, _, _, hT₀, hT₁, hT₂⟩ :=
    exists_semicircle_reflection_pants_lengths ell₀ ell₁ ell₂ h₀ h₁ h₂
  let P := prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr
  let A := prescribedPantsMirrorPairs R₀ R₁ r x hR₀ hR₁ hr
  have hDisjoint := prescribedPantsMirrorFrames_disjoint R₀ R₁ r x hR₀ hR₁ hr hRing hxInner hxOuter
  obtain ⟨o, ho⟩ := prescribedPantsMirrorFrames_nonempty R₀ R₁ r x hR₀ hR₁ hr hRing hxInner
  obtain ⟨hD, hF, hP⟩ := finiteReflectionChamberEvenGroup_geometry P hDisjoint o ho
  obtain ⟨hA₀, hA₁, hA₂⟩ := prescribedPantsMirrorPairs_readout R₀ R₁ r x hR₀ hR₁ hr
  refine ⟨P, o, A, ho, hDisjoint, hD, hF, hP, ?_, ?_, hA₀, hA₁, hA₂⟩
  · intro i
    fin_cases i
    · exact finiteReflectionChamberEvenGroup_original P hDisjoint o ho 0 1 (A 0) hA₀
    · exact finiteReflectionChamberEvenGroup_original P hDisjoint o ho 0 2 (A 1) hA₁
    · exact finiteReflectionChamberEvenGroup_original P hDisjoint o ho 2 1 (A 2) hA₂
  · intro i
    fin_cases i
    · change |Matrix.trace (-semicircleReflectionPair 0 0 R₀ R₁ hR₀.ne' hR₁.ne').val| =
        2 * Real.cosh (ell₀ / 2)
      simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, abs_neg] using hT₀
    · exact hT₁
    · change |Matrix.trace (-semicircleReflectionPair x 0 r R₁ hr.ne' hR₁.ne').val| =
        2 * Real.cosh (ell₂ / 2)
      simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, abs_neg] using hT₂

end WP.V5.Local.BorderedSource
