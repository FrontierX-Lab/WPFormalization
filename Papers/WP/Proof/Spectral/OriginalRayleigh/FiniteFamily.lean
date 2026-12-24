import Papers.WP.Proof.Spectral.OriginalRayleigh.DomainEnergy

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.OriginalRayleigh
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

private lemma coefficient_diagonal (z:ℂ) (a:ℝ) :
    (star z*(z*(a:ℂ))).re=a*‖z‖^2 := by
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Exact OLD quadratic energy of a finite orthonormal family of true
original-domain eigenvectors, including eigenvalue zero. No desired
Rayleigh estimate is an input. -/
theorem actual_finite_eigenfamily_quadratic {ι:Type*} [Fintype ι]
    (u:ι→(ActualOperator.laplacian Γ hG).domain) (lam:ι→ℝ)
    (hu:∀i,(ActualOperator.laplacian Γ hG) (u i)=(lam i:ℂ) • (u i:ActualPDE.L2Space Γ))
    (ho:Orthonormal ℂ (fun i=>(u i:ActualPDE.L2Space Γ))) (c:ι→ℂ) :
    (inner ℂ ((∑i,c i • u i):(ActualPDE.L2Space Γ))
      ((ActualOperator.laplacian Γ hG) (∑i,c i • u i))).re = ∑i,lam i*‖c i‖^2 := by
  classical
  have hU:((∑i,c i • u i):ActualPDE.L2Space Γ)=∑i,c i • (u i:ActualPDE.L2Space Γ):=by simp
  have hu':∀i,(ActualOperator.laplacian Γ hG).toFun (u i)=(lam i:ℂ) • (u i:ActualPDE.L2Space Γ):=hu
  have hA:(ActualOperator.laplacian Γ hG) (∑i,c i • u i)=
      ∑i,(c i*(lam i:ℂ)) • (u i:ActualPDE.L2Space Γ) := by
    change (ActualOperator.laplacian Γ hG).toFun (∑i,c i • u i)=_
    simp only [map_sum,map_smul,hu',smul_smul]
  rw [hU,hA]
  have hInner:=ho.inner_sum c (fun i=>c i*(lam i:ℂ)) Finset.univ
  rw [hInner]
  change Complex.reCLM (∑i,star (c i)*(c i*(lam i:ℂ)))=_
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _=>coefficient_diagonal (c i) (lam i))

lemma actual_finite_orthonormal_mass {ι:Type*} [Fintype ι]
    (u:ι→(ActualOperator.laplacian Γ hG).domain)
    (ho:Orthonormal ℂ (fun i=>(u i:ActualPDE.L2Space Γ))) (c:ι→ℂ) :
    ‖((∑i,c i • u i):ActualPDE.L2Space Γ)‖^2=∑i,‖c i‖^2 := by
  classical
  have hU:((∑i,c i • u i):ActualPDE.L2Space Γ)=∑i,c i • (u i:ActualPDE.L2Space Γ):=by simp
  rw [hU]
  calc
    _ = (inner ℂ (∑i,c i • (u i:ActualPDE.L2Space Γ)) (∑i,c i • (u i:ActualPDE.L2Space Γ))).re :=
      (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
    _ = _ := by
      rw [ho.inner_sum c c Finset.univ]
      change Complex.reCLM (∑i,star (c i)*c i)=_
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (star (c i)*c i).re=‖c i‖^2
      simpa only [Complex.ofReal_one,mul_one,one_mul] using coefficient_diagonal (c i) 1

/-- The actual OLD dual-supremum Rayleigh estimate is PRODUCED for ALL
coefficients of the same finite eigenfamily. This is the missing original
energy premise for the actual modified-geometry transport. -/
theorem actual_finite_eigenfamily_rayleigh {ι:Type*} [Fintype ι]
    (hformal:(ActualOperator.laplacian Γ hG).IsFormalAdjoint (ActualOperator.laplacian Γ hG))
    (hnonnegative:∀v:(ActualOperator.laplacian Γ hG).domain,
      0≤(inner ℂ (v:ActualPDE.L2Space Γ) ((ActualOperator.laplacian Γ hG) v)).re)
    (u:ι→(ActualOperator.laplacian Γ hG).domain) (lam:ι→ℝ)
    (hu:∀i,(ActualOperator.laplacian Γ hG) (u i)=(lam i:ℂ) • (u i:ActualPDE.L2Space Γ))
    (ho:Orthonormal ℂ (fun i=>(u i:ActualPDE.L2Space Γ)))
    (s : ℝ) (hupper : ∀ i, lam i ≤ s) (c:ι→ℂ) :
    WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG ((∑i,c i • u i):ActualPDE.L2Space Γ)≤
      ENNReal.ofReal s*ENNReal.ofReal (‖((∑i,c i • u i):ActualPDE.L2Space Γ)‖^2) := by
  classical
  have he:=actual_energy_eq_domain_inner Γ hG hformal hnonnegative (∑i,c i • u i)
  have hcoe:(((∑i,c i • u i):(ActualOperator.laplacian Γ hG).domain):ActualPDE.L2Space Γ)=
      ∑i,c i • (u i:ActualPDE.L2Space Γ):=by simp
  rw [hcoe] at he
  rw [he,actual_finite_eigenfamily_quadratic Γ hG u lam hu ho c,actual_finite_orthonormal_mass Γ hG u ho c]
  calc
    _ ≤ ENNReal.ofReal (s*(∑i,‖c i‖^2)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hupper i) (sq_nonneg _))
    _ = _:=ENNReal.ofReal_mul' (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
end WP.V5.Spectral.OriginalRayleigh
