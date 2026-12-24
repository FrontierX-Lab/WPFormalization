import Papers.WP.Proof.HigherOrder.V5GaussianFixedAmplitudeMorseMatching

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The literal fixed-s CG2 coefficient equals the even derivative of the
actual transformed amplitude, including its actual inverse Jacobian. -/
lemma gaussian_actual_fixed_CG2 (P : PsiTheory) (p : ℕ)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cfe Bfe ν : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (hν : 0 < ν)
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D)
    (s m : ℕ) (Y : ℝ) (hY : Y ∈ Ico (densityY ν) y₀) :
    iteratedDeriv (2*m) (fun w => gaussianTransformedAmplitude L D s (Y,w)) 0/
      ((2:ℂ)^m*(m.factorial:ℂ))=(fixedAmplitudeCG2Coefficient P p s m (XR Y):ℂ) := by
  have hY0 : 0 < Y := (gaussian_positive_density_parameter ν hν).trans_le hY.1
  obtain ⟨B,β,Γ,hS,hB,hSr,hBr,hvar,hβ,hβ0,hfac,hΓ,hUi,hWa,hU0,hconj,hclose,hpost⟩ :=
    gaussian_actual_physical_germs P p Ω U L S Bc Yc Cfe Bfe ν hfamily hsource D hgeo Y hY hY0
  have he := gaussian_fixed_amplitude_morse_matching P p s (XR Y) S B β (Γ s)
    (fun u => D.morseInverse (Y,u)) (fun u => gaussianNormalizingW D.phase (Y,u))
    hS hB hSr hBr hvar hβ hβ0 hfac (hΓ s).1 (hΓ s).2 hUi hWa hU0 hconj
    D.radius (2/D.radius) D.radius_pos (div_pos (by norm_num) D.radius_pos) hclose m
  rw [(hpost s).iteratedDeriv_eq (2*m)]
  exact he

end WP.HigherOrder.V5
