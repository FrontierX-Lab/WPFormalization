import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.EssentialCylinderExterior
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualLiftedLineExterior

/-! The complete cyclic quotient of the actual untruncated periodic
exterior is a relative cusp in the precise original closed model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.Topology.PeriodicPathLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

/-- The actual nontrivial cyclic subgroup quotient is a punctured complex
plane in both matrix cases. -/
theorem exists_actual_nontrivial_cyclic_puncture (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ≠ 1) :
    Nonempty (OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))) ≃ₜ PuncturedPlane) := by
  rcases lt_or_eq_of_le (abs_trace_ge_two Γ γ) with h | h
  · exact ⟨quotientPuncture γ h⟩
  · obtain ⟨P,q,hform⟩ := exists_signed_unipotent_frame γ h.symm
    have hq : q ≠ 0 := by
      intro hn
      apply hγ
      apply IsCancelSMul.eq_one_of_smul (x := P • (UpperHalfPlane.I : ℍ))
      change (γ : SL(2, ℝ)) • (P • (UpperHalfPlane.I : ℍ)) = P • (UpperHalfPlane.I : ℍ)
      have hc : P * inFrame P γ = (γ : SL(2, ℝ)) * P := by
        simp only [inFrame]
        group
      rw [←mul_smul,←hc,mul_smul,signed_unipotent_action _ _ hform,hn,zero_vadd]
    exact ⟨(parabolicQuotientHomeomorph P γ q hform).trans
      ((Homeomorph.prodComm (AddCircle q) ℝ).trans (cylinderPuncture q hq))⟩

/-- The original attached cyclic exterior keeps the same closed
half-cylinder and the entire literal original attaching trace. -/
theorem actual_cyclic_projected_whole_exterior_is_relativeCusp
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (F : C(unitInterval, ℍ))
    (γ : Γ) (hγ : γ ≠ 1) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (V : Set ℍ) (hOpen : IsOpen V) (hConn : IsConnected V)
    (hInv : Invariant (Subgroup.zpowers (γ : SL(2, ℝ))) V)
    (hAttach : closure V \ V = range (wholeLift Γ F γ hEnd)) :
    let q := OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ)))
    RelativeCusp (q '' V) (q '' range (wholeLift Γ F γ hEnd)) := by
  dsimp only
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
  let q := OrbitSurface.projection H
  let p := SubgroupLoops.inclusion H Γ hH
  let δ : H := ⟨γ,Subgroup.mem_zpowers _⟩
  let g := SubgroupLoops.projectedLoop H F δ hEnd
  have hg : g.Simple := by
    intro s hs t ht he
    apply hf hs ht
    have he' := congrArg p he
    change p (q (F s)) = p (q (F t)) at he'
    rwa [SubgroupLoops.inclusion_projection,SubgroupLoops.inclusion_projection,hF,hF] at he'
  have hG : basedClass g ≠ 1 := by
    intro he
    have hm := FreeLoops.basedClass_projectedLoop H F δ hEnd
    change Loops.fundamentalGroupEquiv H (F 0) (basedClass g) = MulOpposite.op δ at hm
    rw [he,map_one] at hm
    have hk := MulOpposite.op_injective hm.symm
    exact hγ (Subtype.ext (congrArg (fun k : H => (k : SL(2, ℝ))) hk))
  obtain ⟨P⟩ := exists_actual_nontrivial_cyclic_puncture Γ γ hγ
  have hq := OrbitSurface.isOpenQuotientMap_projection H
  have hVC : Invariant H (closure V) := by
    intro g w hw
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul (g : SL(2, ℝ))
    have hE : e '' V ⊆ V := by
      rintro _ ⟨a,ha,rfl⟩
      exact hInv g a ha
    have hI : e '' closure V ⊆ closure V := by
      rw [e.image_closure]
      exact closure_mono hE
    exact hI (mem_image_of_mem e hw)
  have hCl : closure (q '' V) = q '' closure V := by
    apply hq.surjective.preimage_injective
    rw [hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous]
    rw [show q ⁻¹' q '' V = V from preimage_imageDomain H V hInv,
      show q ⁻¹' q '' closure V = closure V from preimage_imageDomain H (closure V) hVC]
  have hDiff : q '' closure V \ q '' V = q '' (closure V \ V) := by
    ext a
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hza⟩
      exact ⟨z,⟨hz,fun hzV => hza (mem_image_of_mem q hzV)⟩,rfl⟩
    · rintro ⟨z,⟨hz,hzV⟩,rfl⟩
      refine ⟨mem_image_of_mem q hz,?_⟩
      intro hm
      exact hzV ((show q ⁻¹' q '' V = V from preimage_imageDomain H V hInv) ▸
        (show z ∈ q ⁻¹' q '' V from hm))
  have hTrace : q '' range (wholeLift Γ F γ hEnd) = g.trace := by
    rw [←range_comp]
    change range (q ∘ periodicExtension (deckHomeomorph Γ γ) F hEnd) = range (q ∘ F)
    exact periodicExtension_projected_range (deckHomeomorph Γ γ) F hEnd q
      (OrbitSurface.projection_smul H ⟨γ,Subgroup.mem_zpowers _⟩)
  rw [hTrace]
  apply relativeCusp_of_whole_essential_cylinder_side P g hg hG (q '' V)
    (hq.isOpenMap _ hOpen) (hConn.image q hq.continuous.continuousOn)
  rw [hCl,hDiff,hAttach,hTrace]

end WP.V5.Stage1.SupportRelativeCandidate
