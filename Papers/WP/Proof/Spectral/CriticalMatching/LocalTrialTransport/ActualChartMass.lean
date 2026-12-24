import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.CompactIntegrals
import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.LiftTransport

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.LocalTrialTransport
open Set MeasureTheory
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

/-- The chart calculation uses the existing actual quotient area, with its
multiplicity-one hypothesis explicit. No independent chart measure is used. -/
theorem actual_chart_integral (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {K : Set ℍ} (hK : MeasurableSet K) (hi : Set.InjOn (OrbitSurface.projection Γ) K)
    (G : ActualPDE.Surface Γ → ℝ) (hG : Measurable G) :
    (∫ z in K, G (OrbitSurface.projection Γ z)) =
      ∫ x in OrbitSurface.projection Γ '' K, G x ∂ActualPDE.surfaceArea Γ := by
  have hm := OrbitSurface.measurePreserving_projection_area_restrict Γ hK hi
  calc
    (∫ z in K, G (OrbitSurface.projection Γ z)) =
        ∫ x, G x ∂Measure.map (OrbitSurface.projection Γ) (volume.restrict K) :=
      (integral_map hm.measurable.aemeasurable hG.aestronglyMeasurable).symm
    _ = _ := by rw [hm.map_eq]

/-- A literal descended Laplacian and a smooth lift family give continuity of
the residual mass on the SAME actual quotient chart. The descended Laplacian
identity is the ordinary raw-operator representation, never an error bound. -/
theorem actual_chart_residual_mass_continuous
    {J : Set ℝ} (hJ : IsCompact J) (Γ : J → Subgroup SL(2,ℝ))
    [∀ s, DiscreteTopology (Γ s)] [∀ s, IsCancelSMul (Γ s) ℍ]
    (u v : ∀ s, ActualPDE.Surface (Γ s) → ℂ)
    (hu : ∀ s, Measurable (u s)) (hv : ∀ s, Measurable (v s))
    (hd : ∀ s z, ActualPDE.positiveHyperbolicExpression (Γ s) (u s) z =
      v s (OrbitSurface.projection (Γ s) z))
    {K : Set ℍ} {D : Set ℂ} {Ω : Set (ℝ × ℂ)} {β : ℝ → ℝ}
    (hK : IsCompact K) (hD : IsOpen D) (hΩ : IsOpen Ω)
    (hKD : ∀ z ∈ K, (z:ℂ) ∈ D)
    (hi : ∀ s, Set.InjOn (OrbitSurface.projection (Γ s)) K)
    (F : ℝ × ℂ → ℂ) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω)
    (hβ : ContinuousOn (fun p : ℝ × ℂ => β p.1) Ω)
    (hJK : ∀ s ∈ J, ∀ z ∈ K, (s,(z:ℂ)) ∈ Ω)
    (hl : ∀ s, EqOn (ActualPDE.zeroExtendedLift (Γ s) (u s)) (fun z => F (s.val,z)) D) :
    Continuous (fun s : J => ∫ x in OrbitSurface.projection (Γ s) '' K,
      ‖v s x - (β s.val:ℂ)*u s x‖^2 ∂ActualPDE.surfaceArea (Γ s)) := by
  have hc := compact_residual_mass_continuous hJ hK hΩ hF hβ hJK
  convert continuousOn_iff_continuous_domRestrict.mp hc using 1
  funext s
  rw [← actual_chart_integral (Γ s) hK.isClosed.measurableSet (hi s)
    (fun x => ‖v s x-(β s.val:ℂ)*u s x‖^2) (by fun_prop)]
  apply setIntegral_congr_fun hK.isClosed.measurableSet
  intro z hz
  have hlz : ActualPDE.zeroExtendedLift (Γ s) (u s) (z:ℂ) = F (s.val,(z:ℂ)) :=
    hl s (hKD z hz)
  have hzval : u s (OrbitSurface.projection (Γ s) z) = F (s.val,(z:ℂ)) := by
    delta ActualPDE.zeroExtendedLift at hlz
    rw [dite_eq_left (show 0 < (z:ℂ).im from z.im_pos)] at hlz
    exact hlz
  have he := (hl s).eventuallyEq_of_mem (hD.mem_nhds (hKD z hz))
  have hΔ := (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds
  dsimp only
  rw [← hd s z]
  delta ActualPDE.positiveHyperbolicExpression
  rw [hΔ,hzval]

end WP.V5.Stage1.LocalTrialTransport
