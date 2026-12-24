import Papers.WP.Proof.Geometry.ProjectiveBoundaryCoordinates
import Papers.WP.Proof.Geometry.CommonOpenGluing

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix OnePoint Set Topology
open OnePointMobiusTopology

/-- The actual topological quotient of three stable patches along their normalized smooth parts. -/
abbrev FourPointTotal := CommonOpenGluing.Glued commonEmbedding commonEmbedding_isOpenEmbedding

def includePatch (i : Fin 3) : StablePatch → FourPointTotal :=
  CommonOpenGluing.inclusion commonEmbedding commonEmbedding_isOpenEmbedding i

theorem includePatch_isOpenEmbedding (i : Fin 3) : IsOpenEmbedding (includePatch i) :=
  CommonOpenGluing.inclusion_isOpenEmbedding commonEmbedding commonEmbedding_isOpenEmbedding i

theorem includePatch_cover (p : FourPointTotal) : ∃ i x, includePatch i x = p :=
  CommonOpenGluing.inclusion_cover commonEmbedding commonEmbedding_isOpenEmbedding p

theorem includePatch_overlap (i j : Fin 3) (z : CommonSmooth) :
    includePatch i (commonEmbedding i z) = includePatch j (commonEmbedding j z) :=
  CommonOpenGluing.inclusion_common commonEmbedding commonEmbedding_isOpenEmbedding i j z

theorem includePatch_eq_iff (i j : Fin 3) (p q : StablePatch) :
    includePatch i p = includePatch j q ↔
      (i = j ∧ p = q) ∨ ∃ z, commonEmbedding i z = p ∧ commonEmbedding j z = q :=
  CommonOpenGluing.inclusion_eq_iff commonEmbedding commonEmbedding_isOpenEmbedding i j p q

def fourPointParameter : FourPointTotal → PLine :=
  CommonOpenGluing.descend commonEmbedding commonEmbedding_isOpenEmbedding patchBase
    (fun i j z => (patchBase_commonEmbedding i z).trans (patchBase_commonEmbedding j z).symm)

@[simp] theorem fourPointParameter_includePatch (i : Fin 3) (p : StablePatch) :
    fourPointParameter (includePatch i p) = patchBase i p := rfl

theorem continuous_fourPointParameter : Continuous fourPointParameter :=
  CommonOpenGluing.continuous_descend commonEmbedding commonEmbedding_isOpenEmbedding patchBase _
    continuous_patchBase

def boundaryPoint : Fin 3 → PLine := ![((0 : ℂ) : PLine), ((1 : ℂ) : PLine), ∞]

theorem boundaryPoint_injective : Function.Injective boundaryPoint := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [boundaryPoint]

theorem reciprocal_coe_eq_one_iff (u : ℂ) :
    reciprocal (u : PLine) = ((1 : ℂ) : PLine) ↔ u = 1 := by
  constructor
  · intro h
    have he := congrArg reciprocal h
    rw [reciprocal_involutive, reciprocal_coe 1 (by norm_num)] at he
    simpa using he
  · rintro rfl
    rw [reciprocal_coe 1 (by norm_num)]
    simp

/-- Each of the three nodal base points occurs in exactly its own patch. -/
theorem patchBase_eq_boundary_iff (i j : Fin 3) (p : StablePatch) :
    patchBase j p = boundaryPoint i ↔ j = i ∧ parameter p.val = 0 := by
  have hp : parameter p.val ≠ 1 := p.property
  fin_cases i <;> fin_cases j <;>
    simp [boundaryPoint, reciprocal_coe_eq_one_iff, reciprocal_coe_ne_zero,
      reciprocal_eq_infty_iff, hp, hp.symm, sub_eq_zero, sub_eq_self]

def centralPatch (p : Fiber 0) : StablePatch :=
  ⟨⟨(0, p.val), p.property⟩, by norm_num [parameter]⟩

theorem continuous_centralPatch : Continuous centralPatch :=
  ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

theorem centralPatch_injective : Function.Injective centralPatch := by
  intro p q h
  apply Subtype.ext
  exact congrArg (fun r : StablePatch => r.val.val.2) h

theorem centralPatch_isEmbedding : IsEmbedding centralPatch :=
  (continuous_centralPatch.isClosedEmbedding centralPatch_injective).isEmbedding

def boundaryFiberMap (i : Fin 3) (p : Fiber 0) : FourPointTotal := includePatch i (centralPatch p)

theorem boundaryFiberMap_isEmbedding (i : Fin 3) : IsEmbedding (boundaryFiberMap i) :=
  (includePatch_isOpenEmbedding i).isEmbedding.comp centralPatch_isEmbedding

theorem parameter_boundaryFiberMap (i : Fin 3) (p : Fiber 0) :
    fourPointParameter (boundaryFiberMap i p) = boundaryPoint i :=
  (patchBase_eq_boundary_iff i i (centralPatch p)).mpr ⟨rfl, rfl⟩

theorem boundaryFiberMap_range (i : Fin 3) :
    range (boundaryFiberMap i) = fourPointParameter ⁻¹' {boundaryPoint i} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact parameter_boundaryFiberMap i q
  · intro hp
    obtain ⟨j, q, rfl⟩ := includePatch_cover p
    have hq := (patchBase_eq_boundary_iff i j q).mp hp
    rcases hq with ⟨rfl, ht⟩
    let r : Fiber 0 := ⟨q.val.val.2, by
      have h := q.val.property
      change Equation (parameter q.val) q.val.val.2.1 q.val.val.2.2 at h
      rwa [ht] at h⟩
    refine ⟨r, congrArg (includePatch j) ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ht.symm rfl

/-- All three actual global boundary fibers are the original two-P¹ nodal gluing. -/
def boundaryFiberHomeomorph (i : Fin 3) :
    Fiber 0 ≃ₜ {p : FourPointTotal // fourPointParameter p = boundaryPoint i} :=
  (boundaryFiberMap_isEmbedding i).toHomeomorph.trans
    (Homeomorph.setCongr (boundaryFiberMap_range i))

@[simp] theorem boundaryFiberHomeomorph_apply (i : Fin 3) (p : Fiber 0) :
    (boundaryFiberHomeomorph i p).val = includePatch i (centralPatch p) := rfl

end WP.Geometry.ProjectiveNodal
