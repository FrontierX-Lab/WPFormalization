import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.GlobalRawContinuity

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MovingObservation
open Set
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups

/-- At the base parameter the actual quotient marking is the identity, since
it is the identity on all genuine projected representatives. -/
theorem quotient_marking_eq_identity (Γ : Subgroup SL(2,ℝ)) (U : Set ℍ)
    (e : (OrbitSurface.projection Γ '' U) ≃ₜ (OrbitSurface.projection Γ '' U))
    (he : ∀ z : U,(e (imageProjection (OrbitSurface.projection Γ) U z)).val=
      OrbitSurface.projection Γ z.val) :
    ∀ x, e x=x := by
  rintro ⟨x,z,hz,rfl⟩
  exact Subtype.ext (he ⟨z,hz⟩)

/-- The compact raw state is recovered on the WHOLE actual base quotient,
including outside the marking domain, where its support condition forces zero. -/
theorem actual_transport_identity (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (U : Set ℍ)
    (e : (OrbitSurface.projection Γ '' U) ≃ₜ (OrbitSurface.projection Γ '' U))
    (he : ∀ z : U,(e (imageProjection (OrbitSurface.projection Γ) U z)).val=
      OrbitSurface.projection Γ z.val)
    (u : ActualPDE.Surface Γ → ℂ) (hs : tsupport u ⊆ OrbitSurface.projection Γ '' U) :
    transport e (fun x => u x.val)=u := by
  funext x
  by_cases hx : x∈OrbitSurface.projection Γ '' U
  · have hfix : e.symm ⟨x,hx⟩=⟨x,hx⟩ := by
      apply e.injective
      rw [e.apply_symm_apply,quotient_marking_eq_identity Γ U e he]
    rw [show x=(⟨x,hx⟩ : OrbitSurface.projection Γ '' U).val from rfl,
      transport_on,hfix]
  · rw [transport_off e _ hx]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))).symm

/-- The base marking need not have definitionally identical image-set
presentations. The genuine commuting triangle suffices on the entire quotient. -/
theorem actual_transport_base_identity (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (U : Set ℍ) (V : Set (ActualPDE.Surface Γ))
    (e : (OrbitSurface.projection Γ '' U) ≃ₜ V)
    (he : ∀ z : U,(e (imageProjection (OrbitSurface.projection Γ) U z)).val=
      OrbitSurface.projection Γ z.val)
    (u : ActualPDE.Surface Γ → ℂ) (hs : tsupport u ⊆ OrbitSurface.projection Γ '' U) :
    transport e (fun x => u x.val)=u := by
  have hval (x : OrbitSurface.projection Γ '' U) : (e x).val=x.val := by
    obtain ⟨z,hz,heq⟩ := x.property
    have hxx : imageProjection (OrbitSurface.projection Γ) U ⟨z,hz⟩=x := Subtype.ext heq
    rw [←hxx]
    exact he ⟨z,hz⟩
  funext x
  by_cases hx : x∈V
  · rw [show x=(⟨x,hx⟩ : V).val from rfl,transport_on]
    exact congrArg u ((hval (e.symm ⟨x,hx⟩)).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)))
  · rw [transport_off e _ hx]
    apply (image_eq_zero_of_notMem_tsupport _).symm
    intro h
    have hh := (e ⟨x,hs h⟩).property
    rw [hval] at hh
    exact hx hh

/-- Raw transport commutes with every actual marked projected representative. -/
theorem marked_raw_value (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁]
    (U : Set ℍ) (φ : ℍ → ℍ)
    (e : (OrbitSurface.projection Γ₀ '' U) ≃ₜ (OrbitSurface.projection Γ₁ '' (φ '' U)))
    (he : ∀ z : U,(e (imageProjection (OrbitSurface.projection Γ₀) U z)).val=
      OrbitSurface.projection Γ₁ (φ z.val)) (u : ActualPDE.Surface Γ₀ → ℂ)
    (z : ℍ) (hz : z∈U) :
    transport e (fun x => u x.val) (OrbitSurface.projection Γ₁ (φ z))=
      u (OrbitSurface.projection Γ₀ z) := by
  rw [←he ⟨z,hz⟩,transport_on,e.symm_apply_apply]
  rfl

end WP.V5.Stage1.MovingObservation
