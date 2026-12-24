import Papers.WP.Proof.Geometry.ProjectiveNodalProper
import Papers.WP.Proof.Geometry.ProjectiveNodalMarks
import Mathlib.Topology.LocalAtTarget

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Set Topology

abbrev SmoothBase := ProjectiveQuadruple.Parameter ℂ
abbrev SmoothPatch := {p : Total // parameter p ≠ 0 ∧ parameter p ≠ 1}
abbrev StablePatch := {p : Total // parameter p ≠ 1}

def smoothProjection (p : SmoothPatch) : SmoothBase := ⟨parameter p.val, p.property⟩

theorem smoothProjection_isProperMap : IsProperMap smoothProjection :=
  parameter_isProperMap.restrictPreimage {t : ℂ | t ≠ 0 ∧ t ≠ 1}

/-- The joint fiber coordinate, with the original total-space and product topologies. -/
def smoothCoordinates (p : SmoothPatch) : SmoothBase × PLine :=
  (smoothProjection p, p.val.val.2.1)

theorem continuous_smoothCoordinates : Continuous smoothCoordinates :=
  ((continuous_parameter.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))

theorem smoothCoordinates_bijective : Function.Bijective smoothCoordinates := by
  constructor
  · intro p q h
    have ht : parameter p.val = parameter q.val :=
      congrArg (fun z : SmoothBase × PLine => z.1.val) h
    have hx : p.val.val.2.1 = q.val.val.2.1 := congrArg Prod.snd h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext ht
    apply Prod.ext hx
    have hp := (equation_iff_graph _ p.property.1 _ _).mp p.val.property
    have hq := (equation_iff_graph _ q.property.1 _ _).mp q.val.property
    rw [hp, hq]
    simp only [ht, hx]
  · rintro ⟨t, x⟩
    let p : Total := ⟨(t.val, (x, graphHomeomorph t.val t.property.1 x)),
      (equation_iff_graph _ t.property.1 _ _).mpr rfl⟩
    exact ⟨⟨p, t.property⟩, rfl⟩

theorem smoothCoordinates_isProperMap : IsProperMap smoothCoordinates :=
  isProperMap_of_comp_of_t2 continuous_smoothCoordinates continuous_fst smoothProjection_isProperMap

/-- A genuine joint trivialization, not merely a list of fiberwise equivalences. -/
def smoothTrivialization : SmoothPatch ≃ₜ SmoothBase × PLine :=
  (Equiv.ofBijective smoothCoordinates smoothCoordinates_bijective).toHomeomorphOfContinuousClosed
    continuous_smoothCoordinates smoothCoordinates_isProperMap.isClosedMap

@[simp] theorem smoothTrivialization_apply (p : SmoothPatch) :
    smoothTrivialization p = (smoothProjection p, p.val.val.2.1) := rfl

theorem smoothTrivialization_inverse_parameter (z : SmoothBase × PLine) :
    parameter (smoothTrivialization.symm z).val = z.1.val :=
  congrArg (fun z : SmoothBase × PLine => z.1.val) (smoothTrivialization.apply_symm_apply z)

theorem smoothTrivialization_inverse_first (z : SmoothBase × PLine) :
    (smoothTrivialization.symm z).val.val.2.1 = z.2 :=
  congrArg Prod.snd (smoothTrivialization.apply_symm_apply z)

def smoothInclusion (p : SmoothPatch) : StablePatch := ⟨p.val, p.property.2⟩

theorem smoothInclusion_isOpenEmbedding : IsOpenEmbedding smoothInclusion := by
  have h := (show IsOpen {p : Total | parameter p ≠ 0 ∧ parameter p ≠ 1} from
    (isOpen_ne.preimage continuous_parameter).inter (isOpen_ne.preimage continuous_parameter))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.subtype_mk _) (fun p q hpq => Subtype.ext (congrArg (fun r : StablePatch => r.val) hpq)) ?_
  exact h.isOpenEmbedding_subtypeVal.isOpenMap.codRestrict (fun p => p.property.2)

theorem smoothInclusion_range : range smoothInclusion = {p : StablePatch | parameter p.val ≠ 0} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact q.property.1
  · intro h
    exact ⟨⟨p.val, h, p.property⟩, rfl⟩

end WP.Geometry.ProjectiveNodal
