import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant
import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualLowFamily
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.OriginalRayleigh
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- ALL positive eigenvalues in the literal closed subquarter prefix. -/
def energySet [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] (t:ℝ) : Finset ActualOperator.LowEnergy := by
  classical
  exact if h : (actualWindowEnergies Γ hG t).Finite then h.toFinset else ∅

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

lemma mem_energySet (t:ℝ) (e:ActualOperator.LowEnergy) :
    e∈energySet Γ hG t ↔ e∈actualWindowEnergies Γ hG t := by
  classical
  have h := actualWindowEnergies_finite Γ hG t
  rw [energySet, dite_eq_left h]
  exact h.mem_toFinset

/-- Each actual energy contributes its ENTIRE complex eigenspace. -/
def modeSpace (t:ℝ) (e:↥(energySet Γ hG t)) : Submodule ℂ (ActualPDE.L2Space Γ) :=
  PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) e.val.val

instance modeSpace_finite (t:ℝ) (e:↥(energySet Γ hG t)) :
    FiniteDimensional ℂ (modeSpace Γ hG t e) :=
  ActualOperator.finite_area_eigenspaces Γ hG e.val.val

/-- No selected multiplicity or omitted residual/cuspidal modes. -/
def ModeIndex (t:ℝ) :=
  Σe:↥(energySet Γ hG t), Fin (Module.finrank ℂ (modeSpace Γ hG t e))

instance modeIndex_fintype (t:ℝ) : Fintype (ModeIndex Γ hG t) :=
  inferInstanceAs (Fintype (Σe:↥(energySet Γ hG t), Fin (Module.finrank ℂ (modeSpace Γ hG t e))))

def modeBasis (t:ℝ) (e:↥(energySet Γ hG t)) :
    OrthonormalBasis (Fin (Module.finrank ℂ (modeSpace Γ hG t e))) ℂ (modeSpace Γ hG t e) :=
  stdOrthonormalBasis ℂ (modeSpace Γ hG t e)

def modeVector (t:ℝ) (i:ModeIndex Γ hG t) : ActualPDE.L2Space Γ :=
  (modeBasis Γ hG t i.1 i.2:modeSpace Γ hG t i.1)

def modeEnergy (t:ℝ) (i:ModeIndex Γ hG t) : ℝ := i.1.val.val

lemma modeVector_mem (t:ℝ) (i:ModeIndex Γ hG t) :
    modeVector Γ hG t i∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) (modeEnergy Γ hG t i) :=
  (modeBasis Γ hG t i.1 i.2).property

lemma modeEnergy_positive_le (t:ℝ) (i:ModeIndex Γ hG t) :
    0 < modeEnergy Γ hG t i ∧ modeEnergy Γ hG t i ≤ t := by
  exact ⟨((mem_energySet Γ hG t i.1.val).mp i.1.property).1,
    ((mem_energySet Γ hG t i.1.val).mp i.1.property).2.1⟩

/-- The union of genuine eigenspace bases is actually orthonormal. -/
theorem modeVector_orthonormal (t:ℝ) : Orthonormal ℂ (modeVector Γ hG t) := by
  have ho:Pairwise (fun e f:↥(energySet Γ hG t)=>
      Submodule.IsOrtho (modeSpace Γ hG t e) (modeSpace Γ hG t f)) := by
    intro e f hne
    apply partial_eigenspaces_orthogonal _ (source_formal_adjoint Γ hG)
    intro he
    apply hne
    apply Subtype.ext
    exact Subtype.ext he
  exact (OrthogonalFamily.of_pairwise ho).orthonormal_sigma_orthonormal
    (fun e=>(modeBasis Γ hG t e).orthonormal)
end WP.V5.Spectral.ActualLowFamily
