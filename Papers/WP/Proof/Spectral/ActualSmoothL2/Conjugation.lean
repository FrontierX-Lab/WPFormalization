import Papers.WP.Proof.Spectral.ActualSmoothL2.Embedding
import Papers.WP.Proof.Spectral.ActualConjugation.L2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualSmoothL2
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualConjugation Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Actual pointwise conjugation, with original source smoothness and
integrability. No arbitrary representative is declared stable. -/
def sourceConjugate (f:sourceSpace Γ) : sourceSpace Γ :=
  ⟨(fun p=>star (f.val p)),smoothSquareIntegrable_conjugate Γ f.val f.property⟩

lemma sourceConjugate_involutive : Function.Involutive (sourceConjugate Γ) := by
  intro f
  apply Subtype.ext
  funext p
  exact star_star (f.val p)

/-- The SAME raw conjugate maps to the genuine L2 conjugate. -/
theorem toActualL2_conjugate (f:sourceSpace Γ) :
    toActualL2 Γ (sourceConjugate Γ f)=actualConjugate Γ (toActualL2 Γ f) :=
  (actualConjugate_toLp Γ f.val f.property.2).symm

/-- Once an actual L2 subspace is proved stable, its genuine raw smooth
preimage is pointwise stable; this does not assert stability of a chosen list. -/
theorem preimage_conjugate (V:Submodule ℂ (ActualPDE.L2Space Γ))
    (hV:∀u∈V,actualConjugate Γ u∈V) (f:sourceSpace Γ)
    (hf:f∈V.comap (toActualL2 Γ)) : sourceConjugate Γ f∈V.comap (toActualL2 Γ) := by
  change toActualL2 Γ (sourceConjugate Γ f)∈V
  rw [toActualL2_conjugate]
  exact hV _ hf
end WP.V5.Spectral.ActualSmoothL2
