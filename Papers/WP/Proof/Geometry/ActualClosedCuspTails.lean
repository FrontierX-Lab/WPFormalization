import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification

/-- The true entire closed cusp tail, retaining the signed original period
and every unbounded height above the actual displacement cut. -/
def actualClosedTail (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (e : ℝ) :
    C(AddCircle q × Ici (cuspCutHeight q e), OrbitSurface Γ) where
  toFun p := actualCylinderInclusion Γ γ P q hform (p.1, p.2.val)
  continuous_toFun := (actualCylinderInclusion Γ γ P q hform).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem range_actualClosedTail (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    Set.range (actualClosedTail Γ γ P q hform e) = closure (cuspRegion Γ e γ) := by
  rw [show closure (cuspRegion Γ e γ) = closedDisplacementImage Γ γ (2 * e) from
    closure_cuspRegion Γ γ P q hform hq e he]
  let E := parabolicQuotientHomeomorph P γ q hform
  ext p
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective _ (E.symm (r.1, r.2.val))
    refine ⟨z, ?_, ?_⟩
    · apply (parabolic_closed_displacement_coordinate_height P γ q hform hq e he z).mpr
      have hh := congrArg (fun a => (E a).2) hz
      simp only [E, parabolicQuotientHomeomorph_projection,
        Homeomorph.apply_symm_apply] at hh
      rw [hh]
      exact r.2.property
    · change cuspInclusion Γ γ (OrbitSurface.projection _ z) = _
      rw [hz]
      rfl
  · rintro ⟨z, hz, rfl⟩
    have hh := (parabolic_closed_displacement_coordinate_height P γ q hform hq e he z).mp hz
    refine ⟨(((cuspCoordinates P z).1 : AddCircle q), ⟨(cuspCoordinates P z).2, hh⟩), ?_⟩
    change cuspInclusion Γ γ (E.symm (E (OrbitSurface.projection _ z))) = _
    rw [E.symm_apply_apply]
    rfl

theorem actualClosedTail_isClosedEmbedding (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4) :
    IsClosedEmbedding (actualClosedTail Γ γ P q hform e) := by
  let E := parabolicQuotientHomeomorph P γ q hform
  let f : AddCircle q × Ici (cuspCutHeight q e) → cyclicCusp γ (1 / 4) :=
    fun p => ⟨E.symm (p.1, p.2.val), by
      apply (cyclicCusp_coordinate_height P γ q hform hq (1 / 4) (by norm_num) _).mpr
      change cuspCutHeight q (1 / 4) < (E (E.symm (p.1, p.2.val))).2
      rw [E.apply_symm_apply]
      exact (cuspCutHeight_strictAnti q hq he hequarter).trans_le p.2.property⟩
  have hf : IsEmbedding f := by
    have hcomp : IsEmbedding (fun p : AddCircle q × Ici (cuspCutHeight q e) =>
        E.symm (p.1, p.2.val)) :=
      E.symm.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
    exact IsEmbedding.of_comp (by
      exact (E.symm.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
      continuous_subtype_val hcomp
  refine ⟨(cuspInclusion_isOpenEmbedding Γ γ hγ.1 hγ.2.1 hγ.2.2
    (1 / 4) (by norm_num)).isEmbedding.comp hf, ?_⟩
  rw [range_actualClosedTail Γ γ P q hform hq e he]
  exact isClosed_closure

/-- A homeomorphism onto the closure of the actual original cusp, obtained
from its genuine entire unbounded tail and the proved ambient closed image. -/
def actualClosedTailHomeomorph (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4) :
    AddCircle q × Ici (cuspCutHeight q e) ≃ₜ closure (cuspRegion Γ e γ) :=
  let h := actualClosedTail_isClosedEmbedding Γ γ hγ P q hform hq e he hequarter
  h.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_actualClosedTail Γ γ P q hform hq e he))

@[simp] theorem actualClosedTailHomeomorph_coe (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4)
    (p : AddCircle q × Ici (cuspCutHeight q e)) :
    (actualClosedTailHomeomorph Γ γ hγ P q hform hq e he hequarter p).val =
      actualCylinderInclusion Γ γ P q hform (p.1, p.2.val) := rfl

end WP.Geometry.HyperbolicCusps
