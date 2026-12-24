import Papers.WP.Proof.Geometry.ParabolicClosedHeight
import Papers.WP.Proof.Geometry.ActualParabolicCuspClasses
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification

/-- Compactness holds for either sign of a genuine nonzero cusp period. -/
theorem compactSpace_addCircle_of_ne_zero (q : ℝ) (hq : q ≠ 0) :
    CompactSpace (AddCircle q) :=
  (AddCircle.homeomorphAddCircle (1 : ℝ) q (by norm_num) hq).compactSpace

/-- The actual constant-height circle, mapped through the original cyclic
quotient into the original ambient orbit surface. -/
def actualHorocycle (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (e : ℝ) : C(AddCircle q, OrbitSurface Γ) where
  toFun x := cuspInclusion Γ γ
    ((parabolicQuotientHomeomorph P γ q hform).symm (x, cuspCutHeight q e))
  continuous_toFun := (cuspInclusion Γ γ).continuous.comp
    ((parabolicQuotientHomeomorph P γ q hform).symm.continuous.comp
      (continuous_id.prodMk continuous_const))

theorem range_actualHorocycle (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    Set.range (actualHorocycle Γ γ P q hform e) =
      OrbitSurface.projection Γ '' {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) = 2 * e} := by
  let E := parabolicQuotientHomeomorph P γ q hform
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers (γ : SL(2, ℝ)))
      (E.symm (x, cuspCutHeight q e))
    refine ⟨z, ?_, ?_⟩
    · apply (parabolic_equal_displacement_coordinate_height P γ q hform hq e he z).mpr
      have hcoord := congrArg (fun t => (E t).2) hz
      simpa only [E, parabolicQuotientHomeomorph_projection,
        Homeomorph.apply_symm_apply] using hcoord
    · change cuspInclusion Γ γ (OrbitSurface.projection _ z) = _
      rw [hz]
      rfl
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(cuspCoordinates P z).1, ?_⟩
    have hheight := (parabolic_equal_displacement_coordinate_height P γ q hform hq e he z).mp hz
    have hcoord : E (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) z) =
        (((cuspCoordinates P z).1 : AddCircle q), cuspCutHeight q e) := by
      change (((cuspCoordinates P z).1 : AddCircle q), (cuspCoordinates P z).2) = _
      rw [hheight]
    change cuspInclusion Γ γ (E.symm _) = _
    rw [← hcoord, E.symm_apply_apply]
    rfl

theorem actualHorocycle_isClosedEmbedding (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4) :
    IsClosedEmbedding (actualHorocycle Γ γ P q hform e) := by
  let := compactSpace_addCircle_of_ne_zero q hq
  apply (actualHorocycle Γ γ P q hform e).continuous.isClosedEmbedding
  intro x y hxy
  let E := parabolicQuotientHomeomorph P γ q hform
  have hmem (a : AddCircle q) : E.symm (a, cuspCutHeight q e) ∈ cyclicCusp γ (1 / 4) := by
    apply (cyclicCusp_coordinate_height P γ q hform hq (1 / 4) (by norm_num) _).mpr
    change cuspCutHeight q (1 / 4) < (E (E.symm (a, cuspCutHeight q e))).2
    rw [E.apply_symm_apply]
    exact cuspCutHeight_strictAnti q hq he hequarter
  have hh := cuspInclusion_injOn Γ γ hγ.1 hγ.2.1 hγ.2.2 (1 / 4) (by norm_num)
    (hmem x) (hmem y) hxy
  have hp := congrArg (fun z => (E z).1) hh
  simpa only [Homeomorph.apply_symm_apply] using hp

/-- Inside the proved outer cusp embedding, membership in a deeper actual
ambient cusp is precisely membership in the original cyclic cusp. -/
theorem cuspInclusion_mem_cuspRegion_iff (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (e : ℝ) (hequarter : e ≤ 1 / 4)
    (p : OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))))
    (hp : p ∈ cyclicCusp γ (1 / 4)) :
    cuspInclusion Γ γ p ∈ cuspRegion Γ e γ ↔ p ∈ cyclicCusp γ e := by
  change cuspInclusion Γ γ p ∈ OrbitSurface.projection Γ '' displacementRegion γ e ↔ _
  rw [← cuspInclusion_image Γ γ e]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hwouter : w ∈ cyclicCusp γ (1 / 4) := by
      obtain ⟨z, hz, rfl⟩ := hw
      refine ⟨z, ?_, rfl⟩
      change dist z ((γ : SL(2, ℝ)) • z) < 2 * (1 / 4)
      change dist z ((γ : SL(2, ℝ)) • z) < 2 * e at hz
      linarith
    have hh := cuspInclusion_injOn Γ γ hγ.1 hγ.2.1 hγ.2.2 (1 / 4) (by norm_num)
      hwouter hp heq
    rwa [← hh]
  · intro hp'
    exact ⟨p, hp', rfl⟩

/-- The actual ambient topological frontier is exactly the actual embedded
horocycle. Local finiteness excludes any missing limit points at infinity. -/
theorem frontier_cuspRegion (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4) :
    frontier (cuspRegion Γ e γ) = Set.range (actualHorocycle Γ γ P q hform e) := by
  rw [(isOpen_cuspRegion Γ e γ).frontier_eq, range_actualHorocycle Γ γ P q hform hq e he]
  change closure (OrbitSurface.projection Γ '' displacementRegion γ e) \ _ = _
  rw [closure_cuspRegion Γ γ P q hform hq e he]
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
    refine ⟨z, le_antisymm hz ?_, rfl⟩
    by_contra hn
    exact hnot ⟨z, lt_of_not_ge hn, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.le, rfl⟩, ?_⟩
    rintro ⟨w, hw, hpw⟩
    have hzouter : z ∈ displacementRegion (γ : SL(2, ℝ)) (1 / 4) := by
      change dist z ((γ : SL(2, ℝ)) • z) < 2 * (1 / 4)
      rw [hz]
      linarith
    have hwouter : w ∈ displacementRegion (γ : SL(2, ℝ)) (1 / 4) := by
      change dist w ((γ : SL(2, ℝ)) • w) < 2 * (1 / 4)
      change dist w ((γ : SL(2, ℝ)) • w) < 2 * e at hw
      linarith
    have heq := cuspInclusion_injOn Γ γ hγ.1 hγ.2.1 hγ.2.2 (1 / 4) (by norm_num)
      (show OrbitSurface.projection _ w ∈ cyclicCusp γ (1 / 4) from ⟨w, hwouter, rfl⟩)
      (show OrbitSurface.projection _ z ∈ cyclicCusp γ (1 / 4) from ⟨z, hzouter, rfl⟩) hpw
    have hheight := congrArg (fun p => (parabolicQuotientHomeomorph P γ q hform p).2) heq
    have hzeq := (parabolic_equal_displacement_coordinate_height P γ q hform hq e he z).mp hz
    have hwlt := (displacementRegion_coordinate_height P γ q hform hq e he w).mp hw
    change (cuspCoordinates P w).2 = (cuspCoordinates P z).2 at hheight
    change cuspCutHeight q e < (cuspCoordinates P w).2 at hwlt
    linarith

end WP.Geometry.HyperbolicCusps
