import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.LocalMobiusTransport
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ActualIsometryPDE

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.IsometricTransplant
open Set Filter MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.MarkedQuotientTransport
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- Local lifts of a genuine hyperbolic marking as isometries of the
original upper half plane. Either orientation is allowed. -/
def LocalHyperbolicInverse (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)} (e : U ≃ₜ V) : Prop :=
  ∀ z : ℍ, OrbitSurface.projection Γ₁ z ∈ V → ∃ E : ℍ ≃ᵢ ℍ,
    ∀ᶠ w : ℍ in 𝓝 z, ∃ hw : OrbitSurface.projection Γ₀ (E w) ∈ U,
      (e ⟨OrbitSurface.projection Γ₀ (E w),hw⟩).val = OrbitSurface.projection Γ₁ w

theorem LocalMobiusInverse.toHyperbolic (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)} {e : U ≃ₜ V}
    (he : LocalMobiusInverse Γ₀ Γ₁ e) : LocalHyperbolicInverse Γ₀ Γ₁ e := by
  intro z hz
  obtain ⟨P,hP⟩ := he z hz
  exact ⟨⟨(Homeomorph.smul P).toEquiv,isometry_smul ℍ P⟩,hP⟩

private theorem transport_lift_eventual_isometry (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)} (e : U ≃ₜ V)
    (u : ActualPDE.Surface Γ₀ → ℂ) (z : ℍ) (E : ℍ ≃ᵢ ℍ)
    (hP : ∀ᶠ w : ℍ in 𝓝 z,∃ hw : OrbitSurface.projection Γ₀ (E w)∈U,
      (e ⟨OrbitSurface.projection Γ₀ (E w),hw⟩).val=OrbitSurface.projection Γ₁ w) :
    ActualPDE.zeroExtendedLift Γ₁ (transport e (fun x : U => u x.val)) =ᶠ[𝓝 (z:ℂ)]
      ActualPDE.zeroExtendedLift Γ₀ u ∘ actualIsometryExpression E := by
  rw [←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq]
  change (fun w : ℍ => ActualPDE.zeroExtendedLift Γ₁ (transport e (fun x : U => u x.val)) (w:ℂ)) =ᶠ[𝓝 z]
    fun w => ActualPDE.zeroExtendedLift Γ₀ u (actualIsometryExpression E (w:ℂ))
  filter_upwards [hP] with w hw
  obtain ⟨hUw,he⟩ := hw
  have hVw : OrbitSurface.projection Γ₁ w∈V := he ▸ (e ⟨_,hUw⟩).property
  have hp : e ⟨OrbitSurface.projection Γ₀ (E w),hUw⟩=⟨OrbitSurface.projection Γ₁ w,hVw⟩ := Subtype.ext he
  rw [actualIsometryExpression_coe]
  delta ActualPDE.zeroExtendedLift
  rw [dite_eq_left (show 0<(w:ℂ).im from w.im_pos),
    dite_eq_left (show 0<((E w:ℍ):ℂ).im from (E w).im_pos)]
  rw [transport_on e _ ⟨OrbitSurface.projection Γ₁ w,hVw⟩,←hp,e.symm_apply_apply]

theorem local_isometry_transport_smooth (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ ℍ]
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)} (e : U ≃ₜ V)
    (hLocal : LocalHyperbolicInverse Γ₀ Γ₁ e)
    (u : ActualPDE.Surface Γ₀ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ₀ u) ActualPDE.upperHalfPlaneSet)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ U) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (ActualPDE.zeroExtendedLift Γ₁ (transport e (fun x : U => u x.val))) ActualPDE.upperHalfPlaneSet := by
  let f := transport e (fun x : U => u x.val)
  have hrc := restrict_compact u hc hs
  have hsV : tsupport f ⊆ V := fun x hx => by
    obtain ⟨y,_,rfl⟩ := transport_support e _ hrc hx
    exact y.property
  have hopen : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  intro z hz
  let w : ℍ := ⟨z,hz⟩
  by_cases hw : OrbitSurface.projection Γ₁ w∈V
  · obtain ⟨E,hP⟩ := hLocal w hw
    have he := transport_lift_eventual_isometry Γ₀ Γ₁ e u w E hP
    have huf := hu.contDiffAt (hopen.mem_nhds (E w).im_pos)
    have hmf : ContDiffAt ℝ (⊤ : ℕ∞) (actualIsometryExpression E) (w:ℂ) :=
      (actualIsometryExpression_realAnalytic E w).contDiffAt
    have hComp : ContDiffAt ℝ (⊤ : ℕ∞)
        (ActualPDE.zeroExtendedLift Γ₀ u ∘ actualIsometryExpression E) (w:ℂ) := by
      apply ContDiffAt.comp _ _ hmf
      rw [actualIsometryExpression_coe]
      exact huf
    exact (hComp.congr_of_eventuallyEq he).contDiffWithinAt
  · have he := lift_eventually_zero Γ₁ f w (fun h => hw (hsV h))
    exact ((contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (0 : ℂ → ℂ) (w:ℂ)).congr_of_eventuallyEq he).contDiffWithinAt

/-- The original actual positive hyperbolic differential expression commutes
with a genuine local isometric transplantation. This is proved from the
literal coordinate formula; no operator/residual transport field is used. -/
theorem local_isometry_transport_laplacian (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁]
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)} (e : U ≃ₜ V)
    (hLocal : LocalHyperbolicInverse Γ₀ Γ₁ e)
    (u v : ActualPDE.Surface Γ₀ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ₀ u) ActualPDE.upperHalfPlaneSet)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ U)
    (hd : ∀ z,ActualPDE.positiveHyperbolicExpression Γ₀ u z=v (OrbitSurface.projection Γ₀ z)) :
    ∀ z,ActualPDE.positiveHyperbolicExpression Γ₁ (transport e (fun x : U => u x.val)) z=
      transport e (fun x : U => v x.val) (OrbitSurface.projection Γ₁ z) := by
  intro z
  by_cases hz : OrbitSurface.projection Γ₁ z∈V
  · obtain ⟨E,hP⟩ := hLocal z hz
    obtain ⟨hUz,hEz⟩ := hP.self_of_nhds
    have hp : e ⟨OrbitSurface.projection Γ₀ (E z),hUz⟩=⟨OrbitSurface.projection Γ₁ z,hz⟩ := Subtype.ext hEz
    have he := transport_lift_eventual_isometry Γ₀ Γ₁ e u z E hP
    have hopen : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
    have huf : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ₀ u) (E z:ℍ) :=
      (hu.contDiffAt (hopen.mem_nhds (E z).im_pos)).of_le (by simp)
    calc
      _ = -((z.im^2:ℝ):ℂ)*Laplacian.laplacian (ActualPDE.zeroExtendedLift Γ₀ u ∘ actualIsometryExpression E) (z:ℂ) :=
        congrArg (fun a : ℂ => -((z.im^2:ℝ):ℂ)*a) (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds
      _ = ActualPDE.positiveHyperbolicExpression Γ₀ u (E z) :=
        positive_hyperbolic_pullback_isometry _ E z huf
      _ = v (OrbitSurface.projection Γ₀ (E z)) := hd (E z)
      _ = _ := by rw [transport_on e _ ⟨OrbitSurface.projection Γ₁ z,hz⟩,←hp,e.symm_apply_apply]
  · have hsV : tsupport (transport e (fun x : U => u x.val)) ⊆ V := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := transport_support e _ (restrict_compact u hc hs) hx
      exact y.property
    rw [positive_expression_off_support Γ₁ _ z (fun h => hz (hsV h)),transport_off e _ hz]

end WP.V5.Stage1.IsometricTransplant
