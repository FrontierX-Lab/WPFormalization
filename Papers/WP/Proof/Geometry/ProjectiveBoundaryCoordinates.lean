import Papers.WP.Proof.Geometry.ProjectiveSmoothTrivialization
import Papers.WP.Proof.Geometry.ProjectiveNodalInfinity

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix OnePoint Set Topology
open OnePointMobiusTopology

def reflectComplex : ℂ ≃ₜ ℂ where
  toFun z := 1 - z
  invFun z := 1 - z
  left_inv z := by ring
  right_inv z := by ring
  continuous_toFun := continuous_const.sub continuous_id
  continuous_invFun := continuous_const.sub continuous_id

def reflectLine : PLine ≃ₜ PLine := reflectComplex.onePointCongr

@[simp] theorem reflectLine_coe (z : ℂ) : reflectLine (z : PLine) = ((1-z : ℂ) : PLine) := rfl
@[simp] theorem reflectLine_infty : reflectLine ∞ = ∞ := rfl

theorem reflectSmoothBase_mem (z : SmoothBase) : 1-z.val ≠ 0 ∧ 1-z.val ≠ 1 := by
  constructor
  · exact sub_ne_zero.mpr z.property.2.symm
  · intro h; apply z.property.1; linear_combination -h

def reflectSmoothBase : SmoothBase ≃ₜ SmoothBase where
  toFun z := ⟨1-z.val, reflectSmoothBase_mem z⟩
  invFun z := ⟨1-z.val, reflectSmoothBase_mem z⟩
  left_inv z := Subtype.ext (by dsimp; ring)
  right_inv z := Subtype.ext (by dsimp; ring)
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk reflectSmoothBase_mem
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk reflectSmoothBase_mem

def inverseSmoothBase : SmoothBase ≃ₜ SmoothBase where
  toFun z := ⟨z.val⁻¹, inv_ne_zero z.property.1, by simpa using z.property.2⟩
  invFun z := ⟨z.val⁻¹, inv_ne_zero z.property.1, by simpa using z.property.2⟩
  left_inv z := Subtype.ext (inv_inv z.val)
  right_inv z := Subtype.ext (inv_inv z.val)
  continuous_toFun := (continuous_subtype_val.inv₀ fun z => z.property.1).subtype_mk _
  continuous_invFun := (continuous_subtype_val.inv₀ fun z => z.property.1).subtype_mk _

/-- These are actual projective transformations, used on both base and fiber coordinates. -/
def boundaryPointHomeomorph : Fin 3 → (PLine ≃ₜ PLine) :=
  ![Homeomorph.refl _, reflectLine, reciprocalHomeomorph]

def boundaryBaseHomeomorph : Fin 3 → (SmoothBase ≃ₜ SmoothBase) :=
  ![Homeomorph.refl _, reflectSmoothBase, inverseSmoothBase]

theorem boundaryBaseHomeomorph_coe (i : Fin 3) (z : SmoothBase) :
    ((boundaryBaseHomeomorph i z).val : PLine) = boundaryPointHomeomorph i (z.val : PLine) := by
  fin_cases i
  · rfl
  · rfl
  · exact (reciprocal_coe z.val z.property.1).symm

abbrev CommonSmooth := SmoothBase × PLine

/-- Actual normalized base and moving point; marked points themselves are allowed. -/
def normalizedSmoothHomeomorph (i : Fin 3) : SmoothPatch ≃ₜ CommonSmooth :=
  smoothTrivialization.trans ((boundaryBaseHomeomorph i).prodCongr (boundaryPointHomeomorph i))

def commonEmbedding (i : Fin 3) (z : CommonSmooth) : StablePatch :=
  smoothInclusion ((normalizedSmoothHomeomorph i).symm z)

theorem commonEmbedding_isOpenEmbedding (i : Fin 3) : IsOpenEmbedding (commonEmbedding i) :=
  smoothInclusion_isOpenEmbedding.comp (normalizedSmoothHomeomorph i).symm.isOpenEmbedding

theorem commonEmbedding_range (i : Fin 3) :
    range (commonEmbedding i) = {p : StablePatch | parameter p.val ≠ 0} := by
  rw [show commonEmbedding i = smoothInclusion ∘ (normalizedSmoothHomeomorph i).symm from rfl,
    Set.range_comp, (normalizedSmoothHomeomorph i).symm.surjective.range_eq, image_univ,
    smoothInclusion_range]

def patchBase (i : Fin 3) (p : StablePatch) : PLine :=
  boundaryPointHomeomorph i (parameter p.val : PLine)

@[simp] theorem patchBase_zero (p : StablePatch) : patchBase 0 p = (parameter p.val : PLine) := rfl
@[simp] theorem patchBase_one (p : StablePatch) : patchBase 1 p = ((1-parameter p.val : ℂ) : PLine) := rfl
@[simp] theorem patchBase_two (p : StablePatch) : patchBase 2 p = reciprocal (parameter p.val : PLine) := rfl

theorem continuous_patchBase (i : Fin 3) : Continuous (patchBase i) :=
  (boundaryPointHomeomorph i).continuous.comp
    (OnePoint.continuous_coe.comp (continuous_parameter.comp continuous_subtype_val))

theorem patchBase_commonEmbedding (i : Fin 3) (z : CommonSmooth) :
    patchBase i (commonEmbedding i z) = (z.1.val : PLine) := by
  have h := congrArg (fun q : CommonSmooth => (q.1.val : PLine))
    ((normalizedSmoothHomeomorph i).apply_symm_apply z)
  change ((boundaryBaseHomeomorph i
    (smoothProjection ((normalizedSmoothHomeomorph i).symm z))).val : PLine) = _ at h
  rw [boundaryBaseHomeomorph_coe] at h
  exact h

/-- Actual relabelings that put the four sections in the common normalized order. -/
def boundaryRelabel : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1]

def patchMark (i : Fin 3) (u : ℂ) (hu : u ≠ 1) (a : Fin 4) : StablePatch :=
  ⟨sectionMap (boundaryRelabel i a) u, hu⟩

theorem patchMark_injective (i : Fin 3) (u : ℂ) (hu : u ≠ 1) :
    Function.Injective (patchMark i u hu) := by
  intro a b h
  apply (boundaryRelabel i).injective
  apply mark_injective u hu
  apply Subtype.ext
  exact congrArg (fun p : StablePatch => p.val.val.2) h

end WP.Geometry.ProjectiveNodal
