import Papers.WP.Proof.Spectral.ActualLowFamily.Basis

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
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The cardinality equals the original closed positive-prefix measure,
with the full complex multiplicity at every actual eigenvalue. -/
theorem modeIndex_card_eq_original_count (t:ℝ) :
    (Fintype.card (ModeIndex Γ hG t):ℝ≥0∞)=
      ActualOperator.lowEnergyMeasure Γ hG {e|e.val ≤ t} := by
  classical
  let : ∀e:ActualOperator.LowEnergy,
      FiniteDimensional ℂ (PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) e.val) :=
    fun e=>ActualOperator.finite_area_eigenspaces Γ hG e.val
  rw [actualLowMeasure_window_finset_sum Γ hG t (energySet Γ hG t) (mem_energySet Γ hG t)]
  have hc : Fintype.card (ModeIndex Γ hG t)=
      ∑e:↥(energySet Γ hG t),Module.finrank ℂ (modeSpace Γ hG t e) := by
    calc
      _ = Fintype.card (Σe:↥(energySet Γ hG t), Fin (Module.finrank ℂ (modeSpace Γ hG t e))) :=
        Fintype.card_congr (Equiv.refl _)
      _ = _ := by simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [hc,Nat.cast_sum]
  simp only [extendedDimension_eq_finrank]
  exact Finset.sum_coe_sort (energySet Γ hG t)
    (fun e:ActualOperator.LowEnergy=>(Module.finrank ℂ (PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) e.val):ℝ≥0∞))

def domainVector (t:ℝ) (i:ModeIndex Γ hG t) : (ActualOperator.laplacian Γ hG).domain :=
  ⟨modeVector Γ hG t i,((mem_eigenspace_iff _ _ _).mp (modeVector_mem Γ hG t i)).choose⟩

lemma domainVector_eigen (t:ℝ) (i:ModeIndex Γ hG t) :
    (ActualOperator.laplacian Γ hG) (domainVector Γ hG t i)=
      (modeEnergy Γ hG t i:ℂ) • (domainVector Γ hG t i:ActualPDE.L2Space Γ) :=
  ((mem_eigenspace_iff _ _ _).mp (modeVector_mem Γ hG t i)).choose_spec

/-- This is an actual complete family, rather than a family of assumed
size or an assumed spectral-count law. Empty prefixes are retained. -/
theorem exists_complete_actual_low_family (t:ℝ) :
    ∃k:ℕ, ∃u:Fin k→(ActualOperator.laplacian Γ hG).domain, ∃lam:Fin k→ℝ,
      (k:ℝ≥0∞)=ActualOperator.lowEnergyMeasure Γ hG {e|e.val ≤ t} ∧
      Orthonormal ℂ (fun i=>(u i:ActualPDE.L2Space Γ)) ∧
      (∀i,0 < lam i ∧ lam i ≤ t) ∧
      (∀i,(ActualOperator.laplacian Γ hG) (u i)=(lam i:ℂ) • (u i:ActualPDE.L2Space Γ)) ∧
      (∀c:Fin k→ℂ,
        WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG ((∑i,c i • u i):ActualPDE.L2Space Γ)≤
          ENNReal.ofReal t*ENNReal.ofReal (‖((∑i,c i • u i):ActualPDE.L2Space Γ)‖^2)) := by
  classical
  let e:Fin (Fintype.card (ModeIndex Γ hG t))≃ModeIndex Γ hG t:=(Fintype.equivFin _).symm
  let u:=fun i=>domainVector Γ hG t (e i)
  let lam:=fun i=>modeEnergy Γ hG t (e i)
  have ho:Orthonormal ℂ (fun i=>(u i:ActualPDE.L2Space Γ)):=
    (modeVector_orthonormal Γ hG t).comp e e.injective
  have hu:∀i,(ActualOperator.laplacian Γ hG) (u i)=(lam i:ℂ) • (u i:ActualPDE.L2Space Γ):=
    fun i=>domainVector_eigen Γ hG t (e i)
  refine ⟨_,u,lam,modeIndex_card_eq_original_count Γ hG t,ho,
    (fun i=>modeEnergy_positive_le Γ hG t (e i)),hu,?_⟩
  intro c
  exact source_finite_eigenfamily_rayleigh Γ hG u lam hu ho t
    (fun i=>(modeEnergy_positive_le Γ hG t (e i)).2) c
end WP.V5.Spectral.ActualLowFamily
