import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalMellinAnalyticZero
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantSelbergSource

/-! The orbital Mellin and its zero value on the same original WP lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

/-- Exact identification of J_X(w) with its two original physical WP
orbital integrands, on the same surface in both time regimes. -/
theorem actual_wp_orbital_heat_mellin_eq {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (w : ℂ) :
    orientedOrbitalHeatMellin (sourceLift W g n hs X).group w =
      (∫ t : ℝ in Ioo 0 1, (t:ℂ)^(w-1)*((actualWpFullHeatOrbital W X (t:ℂ)).re:ℂ)) +
      ∫ t : ℝ in Ioi 1, (t:ℂ)^(w-1)*((((actualWpFullHeatOrbital W X (t:ℂ)).re-1):ℝ):ℂ) := by
  simp only [orientedOrbitalHeatMellin,actualOrientedOrbitalHeatReal,actualWpFullHeatOrbital,dite_eq_left hs]

private theorem actual_wp_orbital_heat_mellin_re {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (t : ℝ) :
    actualOrientedOrbitalHeatReal (sourceLift W g n hs X).group t =
      (actualWpFullHeatOrbital W X (t:ℂ)).re := by
  simp only [actualOrientedOrbitalHeatReal,actualWpFullHeatOrbital,dite_eq_left hs]

include hGraph E hE in
private theorem actual_wp_orbital_heat_mellin_endpoint_data {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    let B := actualOrientedOrbitalHeatReal (sourceLift W g n hs X).group
    IntegrableOn (fun t : ℝ => B t/t) (Ioo 0 1) ∧
      IntegrableOn (fun t : ℝ => (B t-1)/t) (Ioi 1) ∧
      (∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤1/2 →
        0≤B t ∧ B t≤C*Real.exp (-a/t)) ∧
      (∃ δ : ℝ, 0<δ ∧ IntegrableOn (fun t => Real.exp (δ*t)*|(B t-1)/t|) (Ioi (1:ℝ))) := by
  dsimp only
  simp only [actual_wp_orbital_heat_mellin_re W hs X]
  exact ⟨actual_wp_orbital_heat_fixed_small_integrable W hs X,
    actual_wp_orbital_heat_fixed_large_integrable W hGraph E hE hs X,
    actual_wp_orbital_heat_fixed_small_exponential W hs X,
    actual_wp_orbital_heat_fixed_large_moment W hGraph E hE hs X⟩

include hGraph E hE in
/-- The literal orbital Mellin J_X(w) is entire and has the original
zero-subtracted heat integral value on the same WP surface. -/
theorem actual_wp_orbital_heat_mellin_entire {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    (∀ w : ℂ, AnalyticAt ℂ (orientedOrbitalHeatMellin (sourceLift W g n hs X).group) w) ∧
      orientedOrbitalHeatMellin (sourceLift W g n hs X).group 0 =
        Complex.ofReal (actualWpOrbitalHeatIntegral W X) := by
  obtain ⟨hSmall,hLarge,hSmallExp,hLargeExp⟩ :=
    actual_wp_orbital_heat_mellin_endpoint_data W hGraph E hE hs X
  simpa only [orientedOrbitalHeatIntegral,actualWpOrbitalHeatIntegral,actual_wp_orbital_heat_mellin_re W hs X] using
    actual_oriented_orbital_mellin_entire (sourceLift W g n hs X).group hSmall hLarge hSmallExp hLargeExp

include hGraph E hE in
/-- The value at the determinant parameter on the same actual WP lift. -/
theorem actual_wp_orbital_heat_mellin_analytic_zero {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    AnalyticAt ℂ (orientedOrbitalHeatMellin (sourceLift W g n hs X).group) 0 ∧
      orientedOrbitalHeatMellin (sourceLift W g n hs X).group 0 =
        Complex.ofReal (actualWpOrbitalHeatIntegral W X) := by
  obtain ⟨hEntire,hZero⟩ := actual_wp_orbital_heat_mellin_entire W hGraph E hE hs X
  exact ⟨hEntire 0,hZero⟩

include hGraph E hE in
/-- Both zero-subtracted orbital Mellin integrands are absolutely integrable
at every complex parameter on the same native WP surface. -/
theorem actual_wp_orbital_heat_mellin_integrable {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (w : ℂ) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*((actualWpFullHeatOrbital W X (t:ℂ)).re:ℂ)) (Ioo 0 1) ∧
      IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*((((actualWpFullHeatOrbital W X (t:ℂ)).re-1):ℝ):ℂ))
        (Ioi 1) := by
  obtain ⟨hSmall,hLarge,hSmallExp,hLargeExp⟩ :=
    actual_wp_orbital_heat_mellin_endpoint_data W hGraph E hE hs X
  simpa only [actual_wp_orbital_heat_mellin_re W hs X] using
    actual_oriented_orbital_mellin_integrable (sourceLift W g n hs X).group hSmall hLarge hSmallExp hLargeExp w

end WP.V5.Stage1.RegularizedHeat
