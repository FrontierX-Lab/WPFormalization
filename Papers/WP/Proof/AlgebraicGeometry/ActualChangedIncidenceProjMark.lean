import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjAffineScalarPullback

/-! The actual marked section in the scalar-changed relative incidence projectivization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory WP.Geometry.NodeAlgebra WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance changedProjMarkOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v

variable (S : Type) [CommRing S] [Algebra (A u v) S]

private abbrev schemeMap := Spec.map (CommRingCat.ofHom (algebraMap (A u v) S))

/-- The actual comparison isomorphism between changed Proj and the original expanded pullback. -/
def extendedMarkedNodeIncidenceProj_expandedIso :
    extendedMarkedNodeIncidenceProj u v S ≅ expandedEtaleChart u v (schemeMap u v S) := by
  let : IsIso (extendedMarkedNodeIncidenceProj_toExpanded u v S) := extendedMarkedNodeIncidenceProj_toExpanded_isIso u v S
  exact asIso (extendedMarkedNodeIncidenceProj_toExpanded u v S)

/-- The new projective chart maps over the original coefficient scheme through the actual expansion. -/
def changedMarkedNodeProj_projection : extendedMarkedNodeIncidenceProj u v S ⟶ Spec (CommRingCat.of B) :=
  (extendedMarkedNodeIncidenceProj_expandedIso u v S).hom ≫ expandedEtaleChart_projection u v (schemeMap u v S)

variable (σ : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of S))
  (hσ : σ ≫ schemeMap u v S = Spec.map (CommRingCat.ofHom (originalMark u v).toRingHom))

/-- The original marked section pulled into the scalar-changed homogeneous projectivization. -/
def changedMarkedNodeProj_mark : Spec (CommRingCat.of B) ⟶ extendedMarkedNodeIncidenceProj u v S :=
  expandedEtaleChart_mark u v (schemeMap u v S) σ hσ ≫ (extendedMarkedNodeIncidenceProj_expandedIso u v S).inv

/-- The projective chart marking is precisely the chosen mark on the expanded pullback. -/
theorem changedMarkedNodeProj_mark_comp_expanded :
    changedMarkedNodeProj_mark u v S σ hσ ≫ extendedMarkedNodeIncidenceProj_toExpanded u v S =
      expandedEtaleChart_mark u v (schemeMap u v S) σ hσ := by
  change (_ ≫ (extendedMarkedNodeIncidenceProj_expandedIso u v S).inv) ≫
    (extendedMarkedNodeIncidenceProj_expandedIso u v S).hom = _
  simp [Category.assoc]

/-- The projective marking maps to the literal chosen section on the changed chart. -/
theorem changedMarkedNodeProj_mark_contract :
    changedMarkedNodeProj_mark u v S σ hσ ≫ extendedMarkedNodeIncidenceProj_toBase u v S = σ := by
  rw [← extendedMarkedNodeIncidenceProj_toExpanded_snd, ← Category.assoc, changedMarkedNodeProj_mark_comp_expanded]
  exact expandedEtaleChart_mark_contract u v _ σ hσ

/-- The projective marking remains a section of the original coefficient projection. -/
theorem changedMarkedNodeProj_mark_section :
    changedMarkedNodeProj_mark u v S σ hσ ≫ changedMarkedNodeProj_projection u v S = 𝟙 _ := by
  change changedMarkedNodeProj_mark u v S σ hσ ≫
    (extendedMarkedNodeIncidenceProj_toExpanded u v S ≫ expandedEtaleChart_projection u v (schemeMap u v S)) = _
  rw [← Category.assoc, changedMarkedNodeProj_mark_comp_expanded]
  exact expandedEtaleChart_mark_section u v _ σ hσ

variable [Etale (schemeMap u v S)]

/-- The marked section of the changed relative Proj lies in the same actual smooth étale neighbourhood. -/
def changedMarkedNodeProj_mark_smoothNeighbourhood :
    SmoothSectionNeighbourhood (changedMarkedNodeProj_projection u v S) (changedMarkedNodeProj_mark u v S σ hσ) := by
  let ne := expandedEtaleChart_mark_smoothNeighbourhood u v (schemeMap u v S) σ hσ
  let : IsOpenImmersion ne.j := ne.open_j
  refine {
    U := ne.U
    j := ne.j ≫ (extendedMarkedNodeIncidenceProj_expandedIso u v S).inv
    sectionLift := ne.sectionLift
    factor := ?_
    smooth := ?_
  }
  · rw [← Category.assoc, ne.factor, changedMarkedNodeProj_mark]
  · change Smooth ((ne.j ≫ (extendedMarkedNodeIncidenceProj_expandedIso u v S).inv) ≫
      ((extendedMarkedNodeIncidenceProj_expandedIso u v S).hom ≫ expandedEtaleChart_projection u v (schemeMap u v S)))
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact ne.smooth

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
