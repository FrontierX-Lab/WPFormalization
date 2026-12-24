import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjContraction
import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange

/-! The proper expansion on an actual marked étale chart of a nodal family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance etaleExpansionOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

variable {C : Scheme} (e : C ⟶ Spec (CommRingCat.of (OriginalRing u v)))

/-- Pulling the actual node expansion back to a chosen chart uses the original contraction. -/
abbrev expandedEtaleChart := pullback (contraction u v) e

/-- The actual contraction on the chosen chart. -/
def expandedEtaleChart_toOriginal : expandedEtaleChart u v e ⟶ C := pullback.snd _ _

/-- The chart contraction is proper after any base change to the original nodal model. -/
theorem expandedEtaleChart_toOriginal_isProper : IsProper (expandedEtaleChart_toOriginal u v e) := by
  let : IsProper (contraction u v) := contraction_isProper_of_incidenceProj u v
  change IsProper (pullback.snd (contraction u v) e)
  infer_instance

/-- The expanded chart has the same coefficient scheme as the original chart. -/
def expandedEtaleChart_projection : expandedEtaleChart u v e ⟶ Spec (CommRingCat.of B) :=
  pullback.fst _ _ ≫ expandedProjection u v

variable [Etale e]

/-- The actual expanded chart is flat over the original coefficient scheme. -/
theorem expandedEtaleChart_projection_flat : Flat (expandedEtaleChart_projection u v e) := by
  let : Flat (expandedProjection u v) := expandedProjection_flat u v
  let : Etale (pullback.fst (contraction u v) e) := inferInstance
  dsimp only [expandedEtaleChart_projection]
  infer_instance

/-- The actual expanded chart is locally finitely presented over the original coefficient scheme. -/
theorem expandedEtaleChart_projection_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (expandedEtaleChart_projection u v e) := by
  let : LocallyOfFinitePresentation (expandedProjection u v) := expandedProjection_locallyOfFinitePresentation u v
  let : Etale (pullback.fst (contraction u v) e) := inferInstance
  dsimp only [expandedEtaleChart_projection]
  infer_instance

variable (σ : Spec (CommRingCat.of B) ⟶ C)
variable (hσ : σ ≫ e = Spec.map (CommRingCat.ofHom (originalMark u v).toRingHom))

/-- The chosen section through the original node lifts to the expanded chart. -/
def expandedEtaleChart_mark : Spec (CommRingCat.of B) ⟶ expandedEtaleChart u v e :=
  pullback.lift (expandedMark u v) σ (by rw [expandedMark_contract, hσ])

omit [Etale e] in
/-- The lifted mark contracts to the original section on the chosen chart. -/
theorem expandedEtaleChart_mark_contract :
    expandedEtaleChart_mark u v e σ hσ ≫ expandedEtaleChart_toOriginal u v e = σ :=
  pullback.lift_snd _ _ _

omit [Etale e] in
/-- The lifted marking is a section over the actual original coefficient scheme. -/
theorem expandedEtaleChart_mark_section :
    expandedEtaleChart_mark u v e σ hσ ≫ expandedEtaleChart_projection u v e = 𝟙 _ := by
  rw [expandedEtaleChart_projection, ← Category.assoc, expandedEtaleChart_mark, pullback.lift_fst,
    expandedMark_section]

/-- The lifted mark has an actual smooth open neighbourhood in the expanded étale chart. -/
def expandedEtaleChart_mark_smoothNeighbourhood :
    SmoothSectionNeighbourhood (expandedEtaleChart_projection u v e) (expandedEtaleChart_mark u v e σ hσ) := by
  let c := expandedMarkChart u v
  let f := pullback.fst (contraction u v) e
  let m := Spec.map (CommRingCat.ofHom (laurentMark B).toRingHom)
  let j := pullback.fst f c
  let k := pullback.snd f c
  let : Etale f := inferInstance
  let : Etale k := inferInstance
  let : IsOpenImmersion j := inferInstance
  let l := pullback.lift (expandedEtaleChart_mark u v e σ hσ) m (by
    change expandedEtaleChart_mark u v e σ hσ ≫ pullback.fst (contraction u v) e = expandedMark u v
    exact pullback.lift_fst _ _ _)
  let : Smooth (c ≫ expandedProjection u v) := expandedMarkChart_smooth u v
  have hs : Smooth (j ≫ expandedEtaleChart_projection u v e) := by
    have w : j ≫ expandedEtaleChart_projection u v e = k ≫ c ≫ expandedProjection u v := by
      change j ≫ f ≫ expandedProjection u v = _
      rw [← Category.assoc, pullback.condition, Category.assoc]
    rw [w]
    infer_instance
  exact {
    U := pullback f c
    j := j
    sectionLift := l
    factor := pullback.lift_fst _ _ _
    smooth := hs
  }

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
