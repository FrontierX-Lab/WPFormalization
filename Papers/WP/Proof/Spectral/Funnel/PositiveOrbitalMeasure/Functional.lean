import Papers.WP.Proof.Spectral.Funnel.PositiveOrbitalMeasure.FiniteLinear

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.PositiveOrbital
open WP WP.External WP.V5.Spectral WP.V5.Spectral.OrientedFunnel
open WP.V5.Spectral.NativeFullAssembly WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open MeasureTheory Set Real
open scoped CompactlySupported

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
  (BG : ∀s:Waist,CoreGeodesicBackground s)
  (J : PlanarJordanClassics) (PC : PlanarRegionClassics)

include G H A Bsrc Wsrc Dsrc BG J PC

theorem compact_pairing_integrable (phi : C_c(ℝ,ℝ)) :
    IntegrableOn (fun s:ℝ=>(sinh (s/2)/(4*Real.pi^2))*
      physicalOrientedOrbital (evenLift phi) s) (Ioi 0) volume := by
  obtain ⟨T,B,hphi⟩ := compact_even_test phi
  exact source_weighted_oriented_orbital_integrable G H A Bsrc Wsrc Dsrc BG J PC
    (evenLift phi) T B hphi

/-- Linearity is proved from the actual finite primitive/repetition catalog,
its SAME-source full-series dictionary and honest integrability. -/
theorem orbital_pairing_add (phi psi : C_c(ℝ,ℝ)) :
    orbitalPairing (phi+psi)=orbitalPairing phi+orbitalPairing psi := by
  obtain ⟨T,B,hphi⟩ := compact_even_test phi
  obtain ⟨U,D,hpsi⟩ := compact_even_test psi
  have hp : ∀x:ℝ,max T U < |x|→ evenLift phi x=0 :=
    fun x hx=>hphi.2.2.2.2.2 x ((le_max_left _ _).trans_lt hx)
  have hq : ∀x:ℝ,max T U < |x|→ evenLift psi x=0 :=
    fun x hx=>hpsi.2.2.2.2.2 x ((le_max_right _ _).trans_lt hx)
  unfold orbitalPairing
  calc
    _ = ∫s in Ioi 0,
        (sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital (evenLift phi) s+
        (sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital (evenLift psi) s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change 0<s at hs
      have he : evenLift (phi+psi)=evenLift phi+evenLift psi := rfl
      have h := physical_oriented_add G H A Bsrc Wsrc Dsrc
        (evenLift phi) (evenLift psi) (max T U) hp hq ⟨s,hs⟩
      change physicalOrientedOrbital (evenLift phi+evenLift psi) s=_ at h
      change (sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital (evenLift (phi+psi)) s=_
      rw [he,h,mul_add]
    _ = _ := integral_add
      (compact_pairing_integrable G H A Bsrc Wsrc Dsrc BG J PC phi)
      (compact_pairing_integrable G H A Bsrc Wsrc Dsrc BG J PC psi)

omit BG J PC in
theorem orbital_pairing_smul (c : ℝ) (phi : C_c(ℝ,ℝ)) :
    orbitalPairing (c • phi)=c*orbitalPairing phi := by
  obtain ⟨T,B,hphi⟩ := compact_even_test phi
  unfold orbitalPairing
  calc
    _ = ∫s in Ioi 0,c*((sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital (evenLift phi) s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change 0<s at hs
      have he : evenLift (c • phi)=c • evenLift phi := rfl
      have h := physical_oriented_smul G H A Bsrc Wsrc Dsrc
        c (evenLift phi) T hphi.2.2.2.2.2 ⟨s,hs⟩
      change physicalOrientedOrbital (c • evenLift phi) s=_ at h
      change (sinh (s/2)/(4*Real.pi^2))*physicalOrientedOrbital (evenLift (c • phi)) s=_
      rw [he,h]
      ring
    _ = _ := integral_const_mul c _
end WP.V5.Spectral.PositiveOrbital
