import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.AnnulusTransport
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.ObservationNormalization
import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.FiniteActualIntegrals

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.IsometricTransplant
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.MovingObservation WP.V5.Stage1.MovingArea
open WP.V5.Stage1.CuspObservation
open scoped UpperHalfPlane MatrixGroups

/-- The extension by zero respects the literal raw residual. -/
theorem transport_residual
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} {V : Set Y}
    (e : U ≃ₜ V) (u v : X → ℂ) (β : ℝ) :
    transport e (fun x : U => v x.val-(β:ℂ)*u x.val)=
      fun y => transport e (fun x : U => v x.val) y-
        (β:ℂ)*transport e (fun x : U => u x.val) y := by
  funext y
  by_cases hy : y∈V
  · rw [transport_on e _ ⟨y,hy⟩,transport_on e _ ⟨y,hy⟩,transport_on e _ ⟨y,hy⟩]
  · rw [transport_off e _ hy,transport_off e _ hy,transport_off e _ hy]
    simp

/-- Exact equality of ACTUAL L² residual norms under actual area-preserving
transplantation. This is proved from the literal integral, not supplied as an
operator/error/isometry field. -/
theorem actual_transported_residual_norm (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁] [IsCancelSMul Γ₀ ℍ] [IsCancelSMul Γ₁ ℍ]
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V)
    (hMP : MeasurePreserving e ((ActualPDE.surfaceArea Γ₀).comap Subtype.val)
      ((ActualPDE.surfaceArea Γ₁).comap Subtype.val))
    (u v : ActualPDE.Surface Γ₀ → ℂ) (β : ℝ)
    (huz : ∀ x∉U,u x=0) (hvz : ∀ x∉U,v x=0)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ₀)) (hv : MemLp v 2 (ActualPDE.surfaceArea Γ₀))
    (hFu : MemLp (transport e (fun x : U => u x.val)) 2 (ActualPDE.surfaceArea Γ₁))
    (hFv : MemLp (transport e (fun x : U => v x.val)) 2 (ActualPDE.surfaceArea Γ₁)) :
    ‖hFv.toLp (transport e (fun x : U => v x.val))-
      (β:ℂ) • hFu.toLp (transport e (fun x : U => u x.val))‖=
      ‖hv.toLp v-(β:ℂ) • hu.toLp u‖ := by
  have hi := integral_zero_extended_transport hU hV e _ _ hMP
    (fun x => v x-(β:ℂ)*u x)
    (fun x hx => by rw [hvz x hx,huz x hx];simp) (fun z : ℂ => ‖z‖^2) (by simp)
  rw [transport_residual] at hi
  have he₀ := norm_toLp_sq_eq_integral (ActualPDE.surfaceArea Γ₀)
    (v-(β:ℂ) • u) (hv.sub (hu.const_smul (β:ℂ)))
  have he₁ := norm_toLp_sq_eq_integral (ActualPDE.surfaceArea Γ₁)
    (transport e (fun x : U => v x.val)-(β:ℂ) • transport e (fun x : U => u x.val))
    (hFv.sub (hFu.const_smul (β:ℂ)))
  rw [MemLp.toLp_sub hv (hu.const_smul (β:ℂ)),MemLp.toLp_const_smul (β:ℂ) hu] at he₀
  rw [MemLp.toLp_sub hFv (hFu.const_smul (β:ℂ)),MemLp.toLp_const_smul (β:ℂ) hFu] at he₁
  have heq : ‖hFv.toLp (transport e (fun x : U => v x.val))-
      (β:ℂ) • hFu.toLp (transport e (fun x : U => u x.val))‖^2=
      ‖hv.toLp v-(β:ℂ) • hu.toLp u‖^2 := he₁.trans (hi.trans he₀.symm)
  nlinarith [norm_nonneg (hFv.toLp (transport e (fun x : U => v x.val))-
      (β:ℂ) • hFu.toLp (transport e (fun x : U => u x.val))),norm_nonneg (hv.toLp v-(β:ℂ) • hu.toLp u)]

/-- Actual annulus area and the literal normalized observation are preserved,
without any assumed observation identity. -/
theorem actual_transported_observation (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁] [IsCancelSMul Γ₀ ℍ] [IsCancelSMul Γ₁ ℍ]
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V)
    (hMP : MeasurePreserving e ((ActualPDE.surfaceArea Γ₀).comap Subtype.val)
      ((ActualPDE.surfaceArea Γ₁).comap Subtype.val))
    (A : Set (ActualPDE.Surface Γ₀)) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hfin : ActualPDE.surfaceArea Γ₀ A≠⊤)
    (u : ActualPDE.Surface Γ₀ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ₀))
    (hFu : MemLp (transport e (fun x : U => u x.val)) 2 (ActualPDE.surfaceArea Γ₁)) :
    let hB := transportedSet_measurable hU hV e A hA
    let hfinB : ActualPDE.surfaceArea Γ₁ (transportedSet e A)≠⊤ :=
      (transportedSet_measure hU hV e _ _ hMP A hA hAU) ▸ hfin
    inner ℂ (normalizedObservationL2 Γ₁ (transportedSet e A) hB hfinB)
      (hFu.toLp (transport e (fun x : U => u x.val)))=
      inner ℂ (normalizedObservationL2 Γ₀ A hA hfin) (hu.toLp u) := by
  dsimp only
  rw [actual_observation_inner_eq_integral,actual_observation_inner_eq_integral,
    transportedSet_measure hU hV e _ _ hMP A hA hAU,
    setIntegral_transport hU hV e _ _ hMP A hA hAU u]

end WP.V5.Stage1.IsometricTransplant
