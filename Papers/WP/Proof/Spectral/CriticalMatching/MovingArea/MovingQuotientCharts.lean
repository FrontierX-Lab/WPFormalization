import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.MovingJacobian
import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.CompactMeasurableIntegrals
import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.ActualChartMass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingArea
open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups Topology

/-- Actual quotient area in a moving injective chart. The Jacobian is the
computed derivative/height ratio, not a measure-compatibility hypothesis. -/
theorem actual_moving_chart_integral (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (φ : ℍ → ℍ) (Φ : ℂ → ℂ) (hΦ : ∀ z : ℍ, Φ (z:ℂ)=(φ z:ℂ))
    (A : Set ℍ) (hA : MeasurableSet A) (hi : InjOn φ A)
    (hq : InjOn (OrbitSurface.projection Γ) (φ '' A))
    (hd : ∀ z ∈ ((↑) : ℍ → ℂ) '' A, DifferentiableAt ℝ Φ z)
    (g : ActualPDE.Surface Γ → ℝ) (hg : Measurable g) :
    (∫ x in OrbitSurface.projection Γ '' (φ '' A), g x ∂ActualPDE.surfaceArea Γ) =
      ∫ z in A, hyperbolicJacobian Φ z * g (OrbitSurface.projection Γ (φ z)) := by
  have htarget := (coordinate_lift_chart_data φ Φ hΦ A hA hi hd).2.2.2
  rw [←actual_chart_integral Γ htarget hq g hg]
  simpa only [smul_eq_mul] using
    integral_image_hyperbolic φ Φ hΦ A hA hi hd (fun z => g (OrbitSurface.projection Γ z))

/-- Joint smooth target lifts give the ACTUAL pointwise PDE residual, including
the derivative term. This identity is derived locally from the genuine lift,
and does not postulate a residual/error field. -/
theorem residual_in_joint_lift {Γ : Subgroup SL(2,ℝ)}
    (u v : ActualPDE.Surface Γ → ℂ)
    (hd : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z=v (OrbitSurface.projection Γ z))
    {Ω : Set (ℝ × ℂ)} (hΩ : IsOpen Ω) (F : ℝ × ℂ → ℂ) (s β : ℝ)
    (hl : ∀ w : ℂ, (s,w)∈Ω → ActualPDE.zeroExtendedLift Γ u w=F (s,w))
    (z : ℍ) (hz : (s,(z:ℂ))∈Ω) :
    v (OrbitSurface.projection Γ z)-(β:ℂ)*u (OrbitSurface.projection Γ z) =
      -((z.im^2:ℝ):ℂ)*Laplacian.laplacian (fun w => F (s,w)) (z:ℂ) -
        (β:ℂ)*F (s,(z:ℂ)) := by
  have ho : IsOpen {w : ℂ | (s,w)∈Ω} := hΩ.preimage (by fun_prop)
  have hleq : EqOn (ActualPDE.zeroExtendedLift Γ u) (fun w => F (s,w)) {w | (s,w)∈Ω} := hl
  have he : ActualPDE.zeroExtendedLift Γ u =ᶠ[𝓝 (z:ℂ)] (fun w => F (s,w)) :=
    hleq.eventuallyEq_of_mem (ho.mem_nhds hz)
  have hzero : u (OrbitSurface.projection Γ z)=F (s,(z:ℂ)) := by
    have hh := hl (z:ℂ) hz
    change (if hz : 0 < (z:ℂ).im then u (OrbitSurface.projection Γ ⟨(z:ℂ),hz⟩) else 0)=F (s,(z:ℂ)) at hh
    rw [dite_eq_left (show 0 < (z:ℂ).im from z.im_pos)] at hh
    exact hh
  rw [←hd z,hzero]
  delta ActualPDE.positiveHyperbolicExpression
  rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]

/-- Actual residual mass in a genuinely moving quotient chart is continuous.
The pointwise residual is computed from the actual joint lift, while actual
area is supplied by the proved Jacobian formula above. -/
theorem moving_chart_residual_mass_continuous
    {J : Set ℝ} (hJ : IsCompact J) (Γ : J → Subgroup SL(2,ℝ))
    [∀ s, DiscreteTopology (Γ s)] [∀ s, IsCancelSMul (Γ s) ℍ]
    (u v : ∀ s, ActualPDE.Surface (Γ s) → ℂ)
    (hu : ∀ s, Measurable (u s)) (hv : ∀ s, Measurable (v s))
    (hd : ∀ s z, ActualPDE.positiveHyperbolicExpression (Γ s) (u s) z=
      v s (OrbitSurface.projection (Γ s) z))
    {K A : Set ℍ} (hK : IsCompact K) (hA : MeasurableSet A) (hAK : A ⊆ K)
    (φ : ℝ → ℍ → ℍ) (Φ F : ℝ × ℂ → ℂ)
    (hΦ : ∀ (s : ℝ) (z : ℍ), Φ (s,(z:ℂ))=(φ s z:ℂ))
    {Ωs Ωt : Set (ℝ × ℂ)} (hΩs : IsOpen Ωs) (hΩt : IsOpen Ωt)
    (hΦsm : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ωs) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ωt)
    (hpos : ∀ p∈Ωs, 0<(Φ p).im)
    (hJKs : ∀ s∈J, ∀ z∈K, (s,(z:ℂ))∈Ωs)
    (hJKt : ∀ s∈J, ∀ z∈K, (s,(φ s z:ℂ))∈Ωt)
    (hl : ∀ s : J, ∀ w, (s.val,w)∈Ωt →
      ActualPDE.zeroExtendedLift (Γ s) (u s) w=F (s.val,w))
    (hi : ∀ s : J, InjOn (φ s.val) A)
    (hq : ∀ s : J, InjOn (OrbitSurface.projection (Γ s)) (φ s.val '' A))
    (β : ℝ → ℝ) (hβ : ContinuousOn (fun p : ℝ × ℂ => β p.1) Ωt) :
    Continuous (fun s : J => ∫ x in OrbitSurface.projection (Γ s) '' (φ s.val '' A),
      ‖v s x-(β s.val:ℂ)*u s x‖^2 ∂ActualPDE.surfaceArea (Γ s)) := by
  have hcΦ : ContinuousOn (fun p : ℝ × ℍ => Φ (p.1,(p.2:ℂ))) (J ×ˢ K) :=
    hΦsm.continuousOn.comp
      (show ContinuousOn (fun p : ℝ × ℍ => (p.1,(p.2:ℂ))) (J ×ˢ K) from
        (by fun_prop : Continuous (fun p : ℝ × ℍ => (p.1,(p.2:ℂ)))).continuousOn)
      (fun p hp => hJKs p.1 hp.1 p.2 hp.2)
  have hres := (hyperbolic_residual_continuous hΩt hF hβ).comp
    (continuousOn_fst.prodMk hcΦ) (fun p hp => by
      rw [hΦ]
      exact hJKt p.1 hp.1 p.2 hp.2)
  have hjac := (hyperbolicJacobian_continuous hΩs hΦsm hpos).comp
    (show ContinuousOn (fun p : ℝ × ℍ => (p.1,(p.2:ℂ))) (J ×ˢ K) from
      (by fun_prop : Continuous (fun p : ℝ × ℍ => (p.1,(p.2:ℂ)))).continuousOn)
    (fun p hp => hJKs p.1 hp.1 p.2 hp.2)
  let G : ℝ → ℍ → ℝ := fun s z => hyperbolicJacobian (fun w => Φ (s,w)) z *
    ‖-(((φ s z).im^2:ℝ):ℂ)*Laplacian.laplacian (fun w => F (s,w)) (φ s z:ℂ) -
      (β s:ℂ)*F (s,(φ s z:ℂ))‖^2
  have hG : ContinuousOn (Function.uncurry G) (J ×ˢ K) := by
    apply (hjac.mul (hres.norm.pow 2)).congr
    intro p _
    dsimp only [G,Function.uncurry,hyperbolicJacobian,Function.comp_apply,Pi.mul_apply,Pi.pow_apply]
    rw [hΦ]
    rfl
  have hc := compact_measurable_integral_continuous hJ hK hA hAK hG
  convert continuousOn_iff_continuous_domRestrict.mp hc using 1
  funext s
  have hder : ∀ w∈((↑) : ℍ → ℂ) '' A,
      DifferentiableAt ℝ (fun z => Φ (s.val,z)) w := by
    rintro _ ⟨z,hz,rfl⟩
    have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => Φ (s.val,w)) (z:ℂ) :=
      (hΦsm.contDiffAt (hΩs.mem_nhds (hJKs s.val s.property z (hAK hz)))).comp _
        (by fun_prop : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (s.val,w)) (z:ℂ))
    exact hh.differentiableAt (by simp)
  rw [actual_moving_chart_integral (Γ s) (φ s.val) (fun w => Φ (s.val,w))
    (hΦ s.val) A hA (hi s) (hq s) hder (fun x => ‖v s x-(β s.val:ℂ)*u s x‖^2)
      (by fun_prop)]
  apply setIntegral_congr_fun hA
  intro z hz
  dsimp only [G]
  rw [residual_in_joint_lift (u s) (v s) (hd s) hΩt F s.val (β s.val)
    (hl s) (φ s.val z) (hJKt s.val s.property z (hAK hz))]

end WP.V5.Stage1.MovingArea
