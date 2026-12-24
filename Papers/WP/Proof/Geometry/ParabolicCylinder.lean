import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates
import Papers.WP.Proof.Geometry.ActualCuspEmbedding

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification

variable (P A : SL(2, ℝ)) (q : ℝ)
  (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)

include hform in
theorem parabolicCylinderMap_eq_iff_projection (z w : ℍ) :
    parabolicCylinderMap P q z = parabolicCylinderMap P q w ↔
      OrbitSurface.projection (Subgroup.zpowers A) z =
        OrbitSurface.projection (Subgroup.zpowers A) w := by
  rw [parabolicCylinderMap_eq_iff P A q hform, OrbitSurface.projection_eq_iff]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨⟨A ^ n,Subgroup.zpow_mem_zpowers A n⟩,hn⟩
  · rintro ⟨g,hg⟩
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    change (g : SL(2, ℝ)) • z = w at hg
    exact ⟨n,by rw [hn]; exact hg⟩

/-- Coordinates on the actual orbit quotient, without replacing its carrier. -/
def parabolicQuotientCoordinates : OrbitSurface (Subgroup.zpowers A) → AddCircle q × ℝ :=
  Quotient.lift (parabolicCylinderMap P q) fun z w h =>
    (parabolicCylinderMap_eq_iff_projection P A q hform z w).mpr (Quotient.sound h)

@[simp] theorem parabolicQuotientCoordinates_projection (z : ℍ) :
    parabolicQuotientCoordinates P A q hform (OrbitSurface.projection (Subgroup.zpowers A) z) =
      parabolicCylinderMap P q z := rfl

theorem parabolicQuotientCoordinates_injective :
    Function.Injective (parabolicQuotientCoordinates P A q hform) := by
  intro x y h
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) x
  obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) y
  exact (parabolicCylinderMap_eq_iff_projection P A q hform z w).mp h

/-- The genuine cyclic quotient of a parabolic matrix is a cylinder.
This does not assert that its total area is finite. -/
def parabolicQuotientHomeomorph : OrbitSurface (Subgroup.zpowers A) ≃ₜ AddCircle q × ℝ :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨(OrbitSurface.isOpenQuotientMap_projection
      (Subgroup.zpowers A)).isQuotientMap.of_comp_isQuotientMap
      (g := parabolicQuotientCoordinates P A q hform)
      (parabolicCylinderMap_isOpenQuotientMap P q).isQuotientMap,
      parabolicQuotientCoordinates_injective P A q hform⟩).homeomorph
    (parabolicQuotientCoordinates P A q hform)

@[simp] theorem parabolicQuotientHomeomorph_projection (z : ℍ) :
    parabolicQuotientHomeomorph P A q hform (OrbitSurface.projection (Subgroup.zpowers A) z) =
      (((cuspCoordinates P z).1 : AddCircle q), (cuspCoordinates P z).2) := rfl

include hform in
theorem displacementRegion_coordinate_height (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (z : ℍ) :
    z ∈ displacementRegion A e ↔
      Real.log (|q| / (2 * Real.sinh e)) < (cuspCoordinates P z).2 := by
  have hY : 0 < |q| / (2 * Real.sinh e) :=
    div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  have hf := displacementRegion_inFrame P A e (P⁻¹ • z)
  simp only [smul_inv_smul] at hf
  rw [hf]
  change dist (P⁻¹ • z) (inFrame P A • (P⁻¹ • z)) < 2 * e ↔ _
  rw [← signed_mem_horoball_iff _ q e hform he]
  change |q| / (2 * Real.sinh e) < (P⁻¹ • z).im ↔
    Real.log (|q| / (2 * Real.sinh e)) < Real.log (P⁻¹ • z).im
  exact (Real.log_lt_log_iff hY (P⁻¹ • z).im_pos).symm

theorem cyclicCusp_coordinate_height (hq : q ≠ 0) (e : ℝ) (he : 0 < e)
    (p : OrbitSurface (Subgroup.zpowers A)) :
    p ∈ cyclicCusp A e ↔
      Real.log (|q| / (2 * Real.sinh e)) < (parabolicQuotientHomeomorph P A q hform p).2 := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective _ p
  rw [projection_mem_cyclicCusp]
  exact displacementRegion_coordinate_height P A q hform hq e he z

/-- The actual cusp subset is a circle times the explicit logarithmic-height
ray. It is obtained by restricting the actual quotient homeomorphism. -/
def cyclicCuspHomeomorph (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    cyclicCusp A e ≃ₜ
      {p : AddCircle q × ℝ // Real.log (|q| / (2 * Real.sinh e)) < p.2} :=
  (parabolicQuotientHomeomorph P A q hform).subtype
    (cyclicCusp_coordinate_height P A q hform hq e he)

/-- Expose the product topology on the open height ray explicitly. -/
def cylinderRayHomeomorph (c : ℝ) :
    {p : AddCircle q × ℝ // c < p.2} ≃ₜ AddCircle q × Ioi c where
  toFun p := (p.val.1,⟨p.val.2,p.property⟩)
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def cyclicCuspProductHomeomorph (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    cyclicCusp A e ≃ₜ AddCircle q × Ioi (Real.log (|q| / (2 * Real.sinh e))) :=
  (cyclicCuspHomeomorph P A q hform hq e he).trans
    (cylinderRayHomeomorph q _)

include hform in
/-- The genuine cusp cylinder has an unbounded height ray, so it is not
compact. No assertion about finiteness of its area is hidden in this fact. -/
theorem not_compactSpace_cyclicCusp (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    ¬ CompactSpace (cyclicCusp A e) := by
  intro hcompact
  let : CompactSpace (cyclicCusp A e) := hcompact
  let E := cyclicCuspProductHomeomorph P A q hform hq e he
  let c := Real.log (|q| / (2 * Real.sinh e))
  let f : cyclicCusp A e → ℝ := fun x => (E x).2.val
  have hf : Continuous f :=
    continuous_subtype_val.comp (continuous_snd.comp E.continuous)
  have himage : f '' Set.univ = Ioi c := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact (E x).2.property
    · intro hy
      obtain ⟨x,hx⟩ := E.surjective (0,⟨y,hy⟩)
      exact ⟨x,Set.mem_univ _,by change (E x).2.val = y; rw [hx]⟩
  have hc := (isCompact_univ.image hf).bddAbove
  rw [himage] at hc
  exact not_bddAbove_Ioi c hc

end WP.Geometry.HyperbolicCusps
