import Papers.WP.Proof.Spectral.ActualLowFamily.Complete
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualLowFamily
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.OriginalRayleigh
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The actual constant zero mode and ALL positive modes form a genuine
orthonormal family of size original count PLUS ONE. The final minus-one
in the net bound will therefore cancel exactly, with no additive error. -/
theorem exists_actual_low_family_with_constant (t:ℝ) (ht:0 ≤ t) :
    ∃k:ℕ, ∃v:Fin (k+1)→(ActualOperator.laplacian Γ hG).domain, ∃lam:Fin (k+1)→ℝ,
      (k:ℝ≥0∞)=ActualOperator.lowEnergyMeasure Γ hG {e|e.val ≤ t} ∧
      Orthonormal ℂ (fun i=>(v i:ActualPDE.L2Space Γ)) ∧
      (∀i,0 ≤ lam i ∧ lam i ≤ t) ∧
      (∀i,(ActualOperator.laplacian Γ hG) (v i)=(lam i:ℂ) • (v i:ActualPDE.L2Space Γ)) ∧
      lam 0=0 ∧
      (∀c:Fin (k+1)→ℂ,
        WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG ((∑i,c i • v i):ActualPDE.L2Space Γ)≤
          ENNReal.ofReal t*ENNReal.ofReal (‖((∑i,c i • v i):ActualPDE.L2Space Γ)‖^2)) := by
  classical
  obtain ⟨k,u,ell,hk,huo,hpos,hue,hRay⟩:=exists_complete_actual_low_family Γ hG t
  obtain ⟨w,hwn,hwzero,hworth⟩:=exists_actual_unit_constant Γ hG
  let U:Option (Fin k)→(ActualOperator.laplacian Γ hG).domain:=fun i=>i.elim w u
  let L:Option (Fin k)→ℝ:=fun i=>i.elim 0 ell
  have hU:Orthonormal ℂ (fun i=>(U i:ActualPDE.L2Space Γ)) := by
    constructor
    · intro i
      cases i with
      | none=>exact hwn
      | some i=>exact huo.1 i
    · intro i j hij
      cases i with
      | none=>
        cases j with
        | none=>exact False.elim (hij rfl)
        | some j=>
          apply hworth (ell j) (hpos j).1 (u j)
          exact (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff _ _ _).mpr ⟨(u j).property,hue j⟩
      | some i=>
        cases j with
        | none=>
          apply inner_eq_zero_symm.mpr
          apply hworth (ell i) (hpos i).1 (u i)
          exact (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff _ _ _).mpr ⟨(u i).property,hue i⟩
        | some j=>exact huo.2 (fun h=>hij (congrArg some h))
  have hL:∀i,0 ≤ L i ∧ L i ≤ t := by
    intro i
    cases i with
    | none=>exact ⟨le_rfl,ht⟩
    | some i=>exact ⟨(hpos i).1.le,(hpos i).2⟩
  have hUE:∀i,(ActualOperator.laplacian Γ hG) (U i)=(L i:ℂ) • (U i:ActualPDE.L2Space Γ) := by
    intro i
    cases i with
    | none=>simpa [U,L] using hwzero
    | some i=>exact hue i
  let e:Fin (k+1)≃Option (Fin k):=finSuccEquiv' 0
  let v:=fun i=>U (e i)
  let lam:=fun i=>L (e i)
  have hv:Orthonormal ℂ (fun i=>(v i:ActualPDE.L2Space Γ)):=hU.comp e e.injective
  have hve:∀i,(ActualOperator.laplacian Γ hG) (v i)=(lam i:ℂ) • (v i:ActualPDE.L2Space Γ):=
    fun i=>hUE (e i)
  refine ⟨k,v,lam,hk,hv,(fun i=>hL (e i)),hve,?_,?_⟩
  · change L ((finSuccEquiv' 0) 0)=0
    rw [finSuccEquiv'_at]
    rfl
  · intro c
    exact source_finite_eigenfamily_rayleigh Γ hG v lam hve hv t (fun i=>(hL (e i)).2) c
end WP.V5.Spectral.ActualLowFamily
