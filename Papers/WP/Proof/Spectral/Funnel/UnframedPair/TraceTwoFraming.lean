import Papers.WP.Proof.Spectral.Funnel.PairNormalization.MarkedPairNormalization
import Papers.WP.Proof.Spectral.Hecke.Group.HeckeActionIdentities
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness

/-! A trace-two nonidentity ACTUAL matrix is framed by explicit elementary
conjugation. The translation sign is retained and later handled by inversion. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UnframedPairProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ParabolicPairProof
open WP.V5.Spectral.HeckeIndexTwoProof
open scoped MatrixGroups

/-- No cusp-frame datum is supplied. The scalar is nonzero, with its actual sign. -/
theorem trace_two_has_frame (X : SL(2,ℝ)) (htr : Matrix.trace X.val=2) (hne : X≠1) :
    ∃ (P : SL(2,ℝ)) (a : ℝ), a≠0 ∧ P*X*P⁻¹=parabolicA a := by
  by_cases hc : X 1 0=0
  · have ht : X 0 0+X 1 1=2 := by simpa only [Matrix.trace_fin_two] using htr
    have hd : X 0 0*X 1 1-X 0 1*X 1 0=1 := by
      simpa only [Matrix.det_fin_two] using X.property
    rw [hc,mul_zero,sub_zero] at hd
    have h00 : X 0 0=1 := by nlinarith [sq_nonneg (X 0 0-1)]
    have h11 : X 1 1=1 := by linarith
    have hmatrix : X=parabolicA (X 0 1) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00
      · rfl
      · exact hc
      · exact h11
    have hb : X 0 1≠0 := by
      intro h
      apply hne
      rw [hmatrix,h]
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    exact ⟨1,X 0 1,hb,by simpa using hmatrix⟩
  · let Q:=parabolicA ((1-X 0 0)/X 1 0)
    have hQ : Q*X*Q⁻¹=parabolicB (-(X 1 0)) := normalize_parabolic_partner X htr hc
    refine ⟨heckeInversion⁻¹*Q,-(X 1 0),neg_ne_zero.mpr hc,?_⟩
    calc
      _=heckeInversion⁻¹*(Q*X*Q⁻¹)*heckeInversion := by group
      _=heckeInversion⁻¹*parabolicB (-(X 1 0))*heckeInversion := by rw [hQ]
      _=heckeInversion⁻¹*(heckeInversion*parabolicA (-(X 1 0))*heckeInversion⁻¹)*heckeInversion :=
        by rw [inversion_conjugate_A]
      _=_ := by group

end WP.V5.Spectral.UnframedPairProof
