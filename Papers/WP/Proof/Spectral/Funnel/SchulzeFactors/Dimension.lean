import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness
import Mathlib.LinearAlgebra.Dimension.Finite

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeFactors
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped ENNReal
universe u

/-- True dimension-one identification from the EXISTING extended dimension,
without interpreting finrank zero on an infinite-dimensional space. -/
lemma finrank_eq_one_of_extended_dimension {H:Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V:Submodule ℂ H) (hV:V≠⊥) (hdim:extendedDimension V≤1) :
    Module.finrank ℂ V=1 := by
  obtain ⟨u,hu,hune⟩ := exists_nonzero_mem V hV
  apply finrank_eq_one (⟨u,hu⟩:V)
  · intro he
    exact hune (congrArg Subtype.val he)
  · intro v
    obtain ⟨a,ha⟩ := exists_smul_eq_of_extendedDimension_le_one V hdim u hu hune v.val v.property
    exact ⟨a,Subtype.ext ha⟩

end WP.V5.Spectral.SchulzeFactors
