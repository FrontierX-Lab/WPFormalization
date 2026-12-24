import Papers.WP.Proof.Geometry.ActualCompleteBorderedGeometry
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming
import Papers.WP.Proof.Geometry.ParabolicFrame

/-! A literal SL frame preserves the total original orbit area and the
unoriented primitive cusp catalogue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open HyperbolicMargulis HyperbolicModel HyperbolicCollar
open HyperbolicModel.Axial HyperbolicModel.Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (A : SL(2, ℝ))

local notation "H" => conjugatedGroup Γ A
local instance : DiscreteTopology H := conjugatedGroup_discrete Γ A
local instance : IsCancelSMul H ℍ := conjugatedGroup_free Γ A

/-- The exact framed area comparison uses the true pushforward of the
original Borel fundamental domain under the same volume-preserving frame. -/
theorem conjugate_orbit_total_area :
    OrbitSurface.area H univ = OrbitSurface.area Γ univ := by
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul A
  let D := OrbitSurface.fundamentalDomain H
  have hF (g : Γ) : Semiconj e (toFrameEquiv Γ A g • ·) (g • ·) := by
    intro z
    have h := original_action_in_frame Γ A (toFrameEquiv Γ A g) z
    rw [MulEquiv.symm_apply_apply] at h
    exact h.symm
  have hM : MeasurePreserving e.symm volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹) volume
  have hDom := (OrbitSurface.isFundamentalDomain H).image_of_equiv e.toEquiv
    hM.quasiMeasurePreserving (toFrameEquiv Γ A).toEquiv hF
  rw [OrbitSurface.area_eq_map_restrict Γ hDom,
    Measure.map_apply (OrbitSurface.measurable_projection Γ) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,OrbitSurface.area_univ]
  have hImg : e '' D = e.symm ⁻¹' D := e.toEquiv.image_eq_preimage_symm D
  change volume D = volume (e '' D)
  rw [hImg,hM.measure_preimage (OrbitSurface.measurable_fundamentalDomain H).nullMeasurableSet]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem primitive_parabolic_frame_iff (p : Γ) :
    p ∈ primitiveParabolics Γ ↔ toFrameEquiv Γ A p ∈ primitiveParabolics H := by
  let E := toFrameEquiv Γ A
  have ht : Matrix.trace ((E p : H) : SL(2,ℝ)).val = Matrix.trace (p : SL(2,ℝ)).val := by
    simpa only [E,toFrameEquiv_coe,inFrame,inv_inv] using trace_conjugate (p : SL(2,ℝ)) A⁻¹
  change
    (p ≠ 1 ∧ |Matrix.trace (p : SL(2,ℝ)).val| = 2 ∧ ∀ q : Γ, ∀ n : ℕ, 2 ≤ n → q^n ≠ p) ↔
    (E p ≠ 1 ∧ |Matrix.trace ((E p : H) : SL(2,ℝ)).val| = 2 ∧
      ∀ q : H, ∀ n : ℕ, 2 ≤ n → q^n ≠ E p)
  rw [ht]
  constructor
  · rintro ⟨hp,hTrace,hPow⟩
    refine ⟨fun h => hp (E.injective (h.trans E.map_one.symm)),hTrace,?_⟩
    intro q n hn he
    obtain ⟨q,rfl⟩ := E.surjective q
    exact hPow q n hn (E.injective ((map_pow E q n).trans he))
  · rintro ⟨hp,hTrace,hPow⟩
    refine ⟨fun h => hp (h ▸ E.map_one),hTrace,?_⟩
    intro q n hn he
    exact hPow (E q) n hn ((map_pow E q n).symm.trans (congrArg E he))

/-- Framing gives the actual cusp class equivalence, including both
conjugation of the primitive representatives and their inversions. -/
def conjugate_parabolic_cusp_classes :
    ParabolicCuspClass Γ ≃ ParabolicCuspClass H := by
  let E := toFrameEquiv Γ A
  let e := E.toEquiv.subtypeEquiv (primitive_parabolic_frame_iff Γ A)
  have heVal (q : primitiveParabolics Γ) : (e q).val = E q.val := rfl
  apply Quotient.congr e
  intro p q
  rw [← Quotient.eq,← Quotient.eq,parabolicCuspClass_eq_iff,parabolicCuspClass_eq_iff]
  constructor
  · rintro ⟨b,h | h⟩
    · exact ⟨E b,Or.inl (by simpa only [heVal,map_mul,map_inv] using congrArg E h)⟩
    · exact ⟨E b,Or.inr (by simpa only [heVal,map_mul,map_inv] using congrArg E h)⟩
  · rintro ⟨b,h | h⟩
    · obtain ⟨b,rfl⟩ := E.surjective b
      refine ⟨b,Or.inl (E.injective ?_)⟩
      simpa only [heVal,map_mul,map_inv] using h
    · obtain ⟨b,rfl⟩ := E.surjective b
      refine ⟨b,Or.inr (E.injective ?_)⟩
      simpa only [heVal,map_mul,map_inv] using h

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Primitive-cusp membership survives the literal frame equivalence. -/
theorem framed_primitive_parabolic (p : Γ) (hp : p ∈ primitiveParabolics Γ) :
    toFrameEquiv Γ A p ∈ primitiveParabolics H :=
  (primitive_parabolic_frame_iff Γ A p).mp hp

end WP.Geometry.HyperbolicCusps
