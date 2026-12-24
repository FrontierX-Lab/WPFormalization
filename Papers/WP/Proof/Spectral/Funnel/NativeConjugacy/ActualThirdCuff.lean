import Papers.WP.Proof.Spectral.Funnel.NativeConjugacy.PeripheralGroupAlgebra
import Papers.WP.Proof.Spectral.Funnel.UnframedPair.UnframedPairNormalization

/-! The SAME normalizing conjugator retains the ACTUAL third peripheral
class. It is not silently identified with the literal inverse product. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.NativeCoreConjugacyProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.UnframedPairProof
open scoped MatrixGroups

/-- Generic signed-trace application. Physical recognition of Z as the
actual pants boundary is separate and is not part of this matrix theorem. -/
theorem actual_third_cuff_class (X Y Z : SL(2,ℝ)) (w : ℝ) (hw : 0 < w)
    (hX : Matrix.trace X.val=2) (hY : Matrix.trace Y.val=2)
    (hXY : Matrix.trace (X*Y).val=2-w^2) (hZ : X*Y*Z=1) :
    ∃ C : SL(2,ℝ),
      ((C*X*C⁻¹=parabolicA w ∧ C*Y*C⁻¹=parabolicB w) ∨
        (C*X*C⁻¹=(parabolicA w)⁻¹ ∧ C*Y*C⁻¹=(parabolicB w)⁻¹)) ∧
      (Subgroup.closure {X,Y}).map (MulAut.conj C).toMonoidHom=twoParabolicSLGroup w ∧
      ∃ d : SL(2,ℝ), d∈twoParabolicSLGroup w ∧
        (C*Z*C⁻¹=d*(parabolicA w*parabolicB w)*d⁻¹ ∨
          C*Z*C⁻¹=d*(parabolicA w*parabolicB w)⁻¹*d⁻¹) := by
  obtain ⟨C,hPair,hGroup⟩:=unframed_pair_normalization X Y w hw hX hY hXY
  obtain ⟨d,hd,hCuff⟩:=pair_inverse_product_peripheral C X Y (parabolicA w) (parabolicB w) hPair
  have hz : Z=(X*Y)⁻¹ := by
    calc
      Z=(X*Y)⁻¹*((X*Y)*Z) := by group
      _=(X*Y)⁻¹ := by rw [hZ,mul_one]
  refine ⟨C,hPair,hGroup,d,hd,?_⟩
  rw [hz]
  exact hCuff

end WP.V5.Spectral.NativeCoreConjugacyProof
