import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.WeakRadialTail
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.ActualWeakRadialBand

/-! The original full weak Hardy inequality at the actual cusp waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Spectral.CuspAngularNorm

open Filter MeasureTheory Set WP.V5.Stage1.CuspFourier WP.V5.Spectral.CuspHardy
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

/-- At the original width-one cusp frame of any actual weak form function,
the same function and its genuine weak radial derivative have a consistent
radial representative for almost every angle. Its waist trace gives the
original Hardy constants throughout the whole cusp. -/
theorem actual_weak_cusp_radial_hardy
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (j : Fin C.count) (b : ℝ) (hb : 0 < b)
    (hdeep : 1 / (2 * Real.sinh (1 / 4)) < 1 / b)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    {gx gy : Plane → ℂ} (hgrad : IsWeakGradient Γ f gx gy) (hE : weakEnergy Γ f < ⊤) :
    let value := fun (p : Plane) => Cusps.pullback C f j p.2 (1/b + p.1)
    let radial := fun (p : Plane) => moebiusWeakGradientY (C.scaling j)⁻¹ gx gy (p.2,1/b+p.1)
    ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioc 0 1),
      ∃ F : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval F 0 R) ∧
        F =ᵐ[volume.restrict (Ioi 0)] (fun u => (value (u,θ)).re) ∧
        deriv F =ᵐ[volume.restrict (Ioi 0)] (fun u => (radial (u,θ)).re) ∧
        IntegrableOn (massDensity b (fun u => (value (u,θ)).re)) (Ioi 0) ∧
        (∫ u in Ioi 0, b^2*(value (u,θ)).re^2/(1+b*u)^2) ≤
          2*b*(F 0)^2+8*(∫ u in Ioi 0, (radial (u,θ)).re^2) := by
  let Y := 1/b
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let value := fun (p : Plane) => Cusps.pullback C f j p.2 (Y+p.1)
  let radial := fun (p : Plane) => moebiusWeakGradientY (C.scaling j)⁻¹ gx gy (p.2,Y+p.1)
  obtain ⟨F,_hF,_hC,hD,hB⟩ :=
    actual_cusp_strong_radial_band_approximation Γ C j Y hdeep hG hf hgrad hE
  let seq := fun n (p : Plane) => Cusps.pullback C (F n) j p.2 (Y+p.1)
  let dseq := fun n (p : Plane) => fderiv ℝ
    (planeLift Γ (F n) ∘ moebiusPlane (C.scaling j)) (p.2,Y+p.1) (0,1)
  apply ae_weak_radial_halfline_cusp_hardy_of_bands b hb ν value radial (weakEnergy Γ f) hE
  · intro n
    let R : ℝ := (n : ℝ)+1
    exact ⟨(hB R).2.1,actual_cusp_radial_band_energy_le Γ C j Y R hdeep hgrad⟩
  · intro n
    let R : ℝ := (n : ℝ)+1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨hv,hr,hs,hds,hc,hdc⟩ := hB R
    have h := ae_weak_radial_finite_cusp_hardy b R hb hR ν value radial seq dseq
      hv hr hs hds (Eventually.of_forall fun θ n u hu => hD n θ u hu.1) hc hdc
    exact h.mono fun _ ⟨U,hU,hUE,hDU,_⟩ => ⟨U,hU,hUE,hDU⟩

end WP.V5.Spectral.CuspAngularNorm
