import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LocalPhysicalRadialCutoffProduct
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingFermiExpression
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

/-! An actual original graph commutator is the physical radial operator
on the complete measured positive Fermi cell. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.FunnelModes

private theorem actual_physical_partial_as_deriv (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a t : ℝ) :
    radialPartial f (a,t) = deriv (fun x => f (x,t)) a ∧
    radialPartial (radialPartial f) (a,t) = deriv (deriv (fun x => f (x,t))) a ∧
    angularPartial (angularPartial f) (a,t) = deriv (deriv (fun x => f (a,x))) t := by
  have hR (g : ℝ × ℝ → ℂ) (hg : Differentiable ℝ g) (x : ℝ) :
      radialPartial g (x,t) = deriv (fun y => g (y,t)) x :=
    ((hg (x,t)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv.symm
  have hA (g : ℝ × ℝ → ℂ) (hg : Differentiable ℝ g) (x : ℝ) :
      angularPartial g (a,x) = deriv (fun y => g (a,y)) x :=
    ((hg (a,x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x a).prodMk (hasDerivAt_id x))).deriv.symm
  have hf' := hf.differentiable (by simp)
  have hRD : ContDiff ℝ (⊤ : ℕ∞) (radialPartial f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hAD : ContDiff ℝ (⊤ : ℕ∞) (angularPartial f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  refine ⟨hR f hf' a,?_,?_⟩
  · rw [hR _ (hRD.differentiable (by simp)),funext (hR f hf')]
  · rw [hA _ (hAD.differentiable (by simp)),funext (hA f hf')]

set_option maxHeartbeats 600000 in
-- The continuity proof unfolds the physical Fermi pullback only at the final readout.
private theorem actual_fermi_pullback_physical_smooth
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (P : SL(2,ℝ)) (ell : ℝ) (he : 0 < ell) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      u (OrbitSurface.projection Γ (P • fermiPoint (Real.arsinh (p.1/ell)) (ell*p.2)))) := by
  have hS := (actual_fermi_laplacian_expression Γ u hu P ell he).1
  have hRad : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.arsinh (p.1/ell)) :=
    Real.contDiff_arsinh.comp
      ((contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : ℝ × ℝ → ℝ)).div_const ell)
  let f := complexConjugatedFermiPullback Γ u P ell
  let g (p : ℝ × ℝ) := (Real.arsinh (p.1/ell),p.2)
  change ContDiff ℝ (⊤ : ℕ∞) (f ∘ g)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hRad.prodMk contDiff_snd
  exact (show ContDiff ℝ (⊤ : ℕ∞) f from hS).comp hg

/-- The true positive closed differential expression in any original SL
Fermi frame has the exact radial divergence form on the complete cell. -/
theorem actual_fermi_physical_divergence_form
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (P : SL(2,ℝ)) (ell : ℝ) (he : 0 < ell) (a t : ℝ) :
    let X (p : ℝ × ℝ) := P • fermiPoint (Real.arsinh (p.1/ell)) (ell*p.2)
    let f (p : ℝ × ℝ) := u (OrbitSurface.projection Γ (X p))
    ActualPDE.positiveHyperbolicExpression Γ u (X (a,t)) = physicalPinchingLaplacian ell f a t := by
  intro X f
  have hF : ContDiff ℝ (⊤ : ℕ∞) f := actual_fermi_pullback_physical_smooth Γ u hu P ell he
  have hEq := actual_pinching_fermi_expression Γ u hu P ell he (Real.arsinh (a/ell)) t
  have ha : ell*Real.sinh (Real.arsinh (a/ell)) = a := by
    rw [Real.sinh_arsinh,mul_div_cancel₀ _ he.ne']
  dsimp only at hEq
  rw [ha] at hEq
  change ActualPDE.positiveHyperbolicExpression Γ u (X (a,t)) =
    -((ell^2+a^2) • radialPartial (radialPartial f) (a,t) +
      (2*a) • radialPartial f (a,t) + (ell^2+a^2)⁻¹ • angularPartial (angularPartial f) (a,t)) at hEq
  obtain ⟨hr,hrr,htt⟩ := actual_physical_partial_as_deriv f hF a t
  rw [hr,hrr,htt] at hEq
  have huR : ContDiffAt ℝ 2 (fun x => f (x,t)) a :=
    ((hF.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)).contDiffAt
  rw [physicalPinchingLaplacian,pinching_radial_divergence_form ell a (fun x => f (x,t)) huR]
  exact hEq

/-- Under the exact original end cutoff, the actual two original
operators have the literal first normal commutator on the Fermi cell. -/
theorem actual_fermi_physical_graph_commutator
    (H G : Subgroup SL(2,ℝ)) (hHG : H ≤ G)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]
    (u : ActualPDE.Surface G → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable G u)
    (χ : ActualPDE.Surface H → ℂ) (κ : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ)
    (hf : ActualPDE.IsSmoothSquareIntegrable H (fun x => χ x*u (SubgroupLoops.inclusion H G hHG x)))
    (P : SL(2,ℝ)) (ell : ℝ) (he : 0 < ell)
    (hRead : ∀ (a t : ℝ), χ (OrbitSurface.projection H
      (P • fermiPoint (Real.arsinh (a/ell)) (ell*t))) = (κ a : ℂ)) (a t : ℝ) :
    let X (p : ℝ × ℝ) := P • fermiPoint (Real.arsinh (p.1/ell)) (ell*p.2)
    let f (p : ℝ × ℝ) := u (OrbitSurface.projection G (X p))
    ActualPDE.positiveHyperbolicExpression H
        (fun x => χ x*u (SubgroupLoops.inclusion H G hHG x)) (X (a,t)) -
      χ (OrbitSurface.projection H (X (a,t)))*ActualPDE.positiveHyperbolicExpression G u (X (a,t)) =
      -physicalRadialCutoffDifferential (fun x => (ell^2+x^2)*deriv κ x) (fun x => f (x,t)) a := by
  intro X f
  let v (x : ActualPDE.Surface H) := χ x*u (SubgroupLoops.inclusion H G hHG x)
  have hv := actual_fermi_physical_divergence_form H v hf P ell he a t
  have hu' := actual_fermi_physical_divergence_form G u hu P ell he a t
  have hF : ContDiff ℝ (⊤ : ℕ∞) f := actual_fermi_pullback_physical_smooth G u hu P ell he
  have hCut : (fun p : ℝ × ℝ => v (OrbitSurface.projection H (X p))) =
      fun p => (κ p.1 : ℂ)*f p := by
    funext p
    simp only [v,f,X,SubgroupLoops.inclusion_projection,hRead]
  change ActualPDE.positiveHyperbolicExpression H v (X (a,t)) =
    physicalPinchingLaplacian ell (fun p => v (OrbitSurface.projection H (X p))) a t at hv
  change ActualPDE.positiveHyperbolicExpression G u (X (a,t)) = physicalPinchingLaplacian ell f a t at hu'
  rw [hv,hu',hCut,hRead]
  apply physical_pinching_laplacian_cutoff_at ell a t κ f hκ.contDiffAt
  exact ((hF.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)).contDiffAt

/-- The actual original positive-width graph representative is smooth
on the whole signed physical area plane. -/
theorem actual_fermi_original_physical_graph_profile
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (P : SL(2, ℝ)) (ell : ℝ) (he : 0 < ell) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ =>
      u (OrbitSurface.projection Γ (P • fermiPoint (Real.arsinh (p.1 / ell)) (ell * p.2)))) :=
  (actual_fermi_pullback_physical_smooth Γ u hu P ell he).of_le (by simp)

end WP.V5.Spectral.SchulzeExact
