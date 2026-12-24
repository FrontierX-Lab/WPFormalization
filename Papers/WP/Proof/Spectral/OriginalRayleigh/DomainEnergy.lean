import Papers.WP.Proof.Spectral.ActualDualEnergy

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.OriginalRayleigh
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- Completing the square on the ORIGINAL actual partial operator domain.
Only its normal formal-adjoint and nonnegative properties are used. -/
lemma actual_domain_square_bound (hformal:(ActualOperator.laplacian Γ hG).IsFormalAdjoint (ActualOperator.laplacian Γ hG))
    (hnonnegative:∀v:(ActualOperator.laplacian Γ hG).domain,0≤(inner ℂ (v:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) v)).re)
    (u v:(ActualOperator.laplacian Γ hG).domain) :
    2*(inner ℂ (u:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) v)).re-
      (inner ℂ (v:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) v)).re≤
      (inner ℂ (u:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) u)).re := by
  have hn:=hnonnegative (v-u)
  have he:(inner ℂ (v:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) u)).re=
      (inner ℂ (u:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) v)).re := by
    calc
      _ = (inner ℂ ((ActualOperator.laplacian Γ hG) u) (v:ActualPDE.L2Space Γ)).re :=
        inner_re_symm (𝕜:=ℂ) _ _
      _ = _ := congrArg Complex.re (hformal u v)
  have hsub:((v-u:(ActualOperator.laplacian Γ hG).domain):ActualPDE.L2Space Γ)=
      (v:ActualPDE.L2Space Γ)-(u:ActualPDE.L2Space Γ):=rfl
  have hA:(ActualOperator.laplacian Γ hG) (v-u)=
      (ActualOperator.laplacian Γ hG) v-(ActualOperator.laplacian Γ hG) u:=
    map_sub (ActualOperator.laplacian Γ hG).toFun v u
  rw [hsub,hA] at hn
  simp only [inner_sub_left,inner_sub_right,Complex.sub_re] at hn
  rw [he] at hn
  linarith

/-- The literal dual SUPREMUM equals the ORIGINAL operator quadratic
energy on its true domain. This proves the supremum, rather than assuming
an energy formula or a desired low-space Rayleigh result. -/
theorem actual_energy_eq_domain_inner (hformal:(ActualOperator.laplacian Γ hG).IsFormalAdjoint (ActualOperator.laplacian Γ hG))
    (hnonnegative:∀v:(ActualOperator.laplacian Γ hG).domain,0≤(inner ℂ (v:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) v)).re)
    (u:(ActualOperator.laplacian Γ hG).domain) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG (u:ActualPDE.L2Space Γ)=
      ENNReal.ofReal (inner ℂ (u:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) u)).re := by
  unfold WP.V5.DenseSpectral.ActualDualEnergy.energy
  apply le_antisymm
  · exact iSup_le (fun v=>ENNReal.ofReal_le_ofReal (actual_domain_square_bound Γ hG hformal hnonnegative u v))
  · apply le_iSup_of_le u
    apply le_of_eq
    congr 1
    ring
end WP.V5.Spectral.OriginalRayleigh
