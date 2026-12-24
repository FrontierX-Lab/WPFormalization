import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.CompactTransport

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.LocalTrialTransport
open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups Topology

/-- The literal open preimage of a quotient set in the complex upper plane. -/
def liftedOpen (Γ : Subgroup SL(2,ℝ)) (U : Set (ActualPDE.Surface Γ)) : Set ℂ :=
  ((↑) : ℍ → ℂ) '' (OrbitSurface.projection Γ ⁻¹' U)

theorem liftedOpen_isOpen (Γ : Subgroup SL(2,ℝ))
    {U : Set (ActualPDE.Surface Γ)} (hU : IsOpen U) : IsOpen (liftedOpen Γ U) :=
  UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (hU.preimage (OrbitSurface.continuous_projection Γ))

theorem mem_liftedOpen (Γ : Subgroup SL(2,ℝ))
    (U : Set (ActualPDE.Surface Γ)) (z : ℍ) :
    (z:ℂ) ∈ liftedOpen Γ U ↔ OrbitSurface.projection Γ z ∈ U := by
  constructor
  · rintro ⟨w,hw,he⟩
    exact UpperHalfPlane.coe_injective he ▸ hw
  · intro hz
    exact ⟨z,hz,rfl⟩

theorem smooth_raw_continuous (Γ : Subgroup SL(2,ℝ))
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u)
      ActualPDE.upperHalfPlaneSet) : Continuous u := by
  apply (OrbitSurface.continuous_iff Γ u).mpr
  have hh : ContinuousOn (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet :=
    hu.continuousOn
  have hc := hh.comp_continuous UpperHalfPlane.continuous_coe
    (fun z : ℍ => z.im_pos)
  convert hc using 1
  funext z
  delta ActualPDE.zeroExtendedLift
  simp only [Function.comp_apply]
  rw [dite_eq_left (show 0 < (z:ℂ).im from z.im_pos)]

/-- A genuine covering-compatible inverse chart gives the actual transported
lift, not a stipulated operator or trial identity. -/
theorem transport_lift_eq (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁]
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)}
    (h : U ≃ₜ V) (u : ActualPDE.Surface Γ₀ → ℂ) (ψ : ℂ → ℂ)
    (hψ : ∀ (z : ℍ) (hz : OrbitSurface.projection Γ₁ z ∈ V),
      ∃ w : ℍ, ψ (z:ℂ) = (w:ℂ) ∧
        OrbitSurface.projection Γ₀ w = (h.symm ⟨OrbitSurface.projection Γ₁ z,hz⟩).val) :
    EqOn (ActualPDE.zeroExtendedLift Γ₁ (transport h (fun x : U => u x.val)))
      (ActualPDE.zeroExtendedLift Γ₀ u ∘ ψ) (liftedOpen Γ₁ V) := by
  rintro z ⟨v,hv,rfl⟩
  obtain ⟨w,hw,he⟩ := hψ v hv
  delta ActualPDE.zeroExtendedLift
  simp only [Function.comp_apply, hw]
  rw [dite_eq_left (show 0 < (v:ℂ).im from v.im_pos),
    dite_eq_left (show 0 < (w:ℂ).im from w.im_pos)]
  exact (transport_on h (fun x : U => u x.val) ⟨OrbitSurface.projection Γ₁ v,hv⟩).trans
    (congrArg u he.symm)

/-- Full smoothness and actual-area L2 integrability of the constructed compact
transport. Only a normal inverse-chart/cover dictionary is supplied. -/
theorem actual_transport_smooth_square_integrable (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ ℍ]
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)}
    (hV : IsOpen V) (h : U ≃ₜ V) (u : ActualPDE.Surface Γ₀ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ₀ u)
      ActualPDE.upperHalfPlaneSet)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ U) (ψ : ℂ → ℂ)
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) ψ (liftedOpen Γ₁ V))
    (hψ : ∀ (z : ℍ) (hz : OrbitSurface.projection Γ₁ z ∈ V),
      ∃ w : ℍ, ψ (z:ℂ) = (w:ℂ) ∧
        OrbitSurface.projection Γ₀ w = (h.symm ⟨OrbitSurface.projection Γ₁ z,hz⟩).val) :
    ActualPDE.IsSmoothSquareIntegrable Γ₁ (transport h (fun x : U => u x.val)) := by
  let f := transport h (fun x : U => u x.val)
  have hrc := restrict_compact u hc hs
  have hcf : HasCompactSupport f := transport_compact h _ hrc
  have htf : tsupport f ⊆ V := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := transport_support h _ hrc hx
    exact v.property
  refine ⟨?_,actual_transport_memLp Γ₀ Γ₁ hV h _
    ((smooth_raw_continuous Γ₀ u hu).comp continuous_subtype_val) hrc⟩
  have ho := liftedOpen_isOpen Γ₁ hV
  have he := transport_lift_eq Γ₀ Γ₁ h u ψ hψ
  have hm : MapsTo ψ (liftedOpen Γ₁ V) ActualPDE.upperHalfPlaneSet := by
    rintro z ⟨v,hv,rfl⟩
    obtain ⟨w,hw,_⟩ := hψ v hv
    change 0 < (ψ (v:ℂ)).im
    rw [hw]
    exact w.im_pos
  have hlocal := (hu.comp hsm hm).congr he
  intro z hz
  let v : ℍ := ⟨z,hz⟩
  by_cases hv : OrbitSurface.projection Γ₁ v ∈ V
  · exact ((hlocal.contDiffAt (ho.mem_nhds ((mem_liftedOpen Γ₁ V v).mpr hv)))).contDiffWithinAt
  · have hnot : OrbitSurface.projection Γ₁ v ∉ tsupport f := fun hh => hv (htf hh)
    have hzero := notMem_tsupport_iff_eventuallyEq.mp hnot
    have heq : ActualPDE.zeroExtendedLift Γ₁ f =ᶠ[𝓝 z] 0 := by
      have heqH : (fun w : ℍ => f (OrbitSurface.projection Γ₁ w)) =ᶠ[𝓝 v] 0 :=
        hzero.comp_tendsto (OrbitSurface.continuous_projection Γ₁).continuousAt
      change ActualPDE.zeroExtendedLift Γ₁ f =ᶠ[𝓝 (v:ℂ)] 0
      rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq]
      change (fun w : ℍ => ActualPDE.zeroExtendedLift Γ₁ f (w:ℂ)) =ᶠ[𝓝 v] 0
      exact heqH.mono fun w hw => by
        delta ActualPDE.zeroExtendedLift
        dsimp only
        rw [dite_eq_left (show 0 < (w:ℂ).im from w.im_pos)]
        exact hw
    exact ((contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (0 : ℂ → ℂ) z).congr_of_eventuallyEq
      heq).contDiffWithinAt

/-- The Laplacian of the transported raw state is computed from its literal
inverse-chart pullback. No residual bound is an input. -/
theorem actual_transport_laplacian (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁]
    {U : Set (ActualPDE.Surface Γ₀)} {V : Set (ActualPDE.Surface Γ₁)}
    (hV : IsOpen V) (h : U ≃ₜ V) (u : ActualPDE.Surface Γ₀ → ℂ) (ψ : ℂ → ℂ)
    (hψ : ∀ (z : ℍ) (hz : OrbitSurface.projection Γ₁ z ∈ V),
      ∃ w : ℍ, ψ (z:ℂ) = (w:ℂ) ∧
        OrbitSurface.projection Γ₀ w = (h.symm ⟨OrbitSurface.projection Γ₁ z,hz⟩).val)
    (z : ℍ) (hz : OrbitSurface.projection Γ₁ z ∈ V) :
    ActualPDE.positiveHyperbolicExpression Γ₁ (transport h (fun x : U => u x.val)) z =
      -((z.im^2 : ℝ):ℂ) * Laplacian.laplacian (ActualPDE.zeroExtendedLift Γ₀ u ∘ ψ) (z:ℂ) := by
  have he := (transport_lift_eq Γ₀ Γ₁ h u ψ hψ).eventuallyEq_of_mem
    ((liftedOpen_isOpen Γ₁ hV).mem_nhds ((mem_liftedOpen Γ₁ V z).mpr hz))
  exact congrArg (fun a : ℂ => -((z.im^2 : ℝ):ℂ)*a)
    (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds

end WP.V5.Stage1.LocalTrialTransport
