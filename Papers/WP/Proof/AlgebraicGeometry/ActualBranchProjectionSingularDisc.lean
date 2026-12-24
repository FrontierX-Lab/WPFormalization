import Papers.WP.Proof.AlgebraicGeometry.ActualNodalAtClosedPoints

/-! The parameter vanishes precisely over the singular centre in the quadratic chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra

variable {V : Type} [CommRing V] [IsLocalRing V]
local notation "k" => ResidueField V
local notation "ι" => Spec.map (CommRingCat.ofHom (residue V))

variable {T : Scheme.{0}} {p : T ⟶ pt V} {x : T} {P : Type} [CommRing P] [Algebra V P]
  {F : V[X] →ₐ[V] P}

def Disc.window (D : Disc p x F) (t : pt (Localization.Away (F D.s))) :
    Window p (D.inc t) P where
  src := pt (Localization.Away (F D.s))
  inc := D.inc
  coord := Spec.algebraMap P _
  inc_open := D.inc_open
  coord_open := IsOpenImmersion.of_isLocalization (F D.s)
  point := t
  atPoint := rfl
  base := by
    rw [D.base]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq _ _ _))

theorem Disc.singular [LocallyOfFinitePresentation p] {d : V} (hd : d ∈ maximalIdeal V)
    (D : Disc p x (quadraticCoordinate d))
    (t : pt (Localization.Away (quadraticCoordinate d D.s)))
    (z : ↥(pullback p ι)) (hz : D.inc t = pullback.fst p ι z)
    (h : algebraMap (NodeRing V d) (Localization.Away (quadraticCoordinate d D.s))
      (quadraticCoordinate d X) ∈ t.asIdeal)
    (hn : AtWorstNodal (pullback.snd p ι)) : z ∉ (pullback.snd p ι).smoothLocus := by
  let W := D.window t
  have he : p (D.inc t) = closedPoint V := by
    rw [hz,← Scheme.Hom.comp_apply,pullback.condition,Scheme.Hom.comp_apply,
      Subsingleton.elim (pullback.snd p ι z) (closedPoint (k))]
    exact comap_closedPoint (residue V)
  let I := W.centre.asIdeal
  have hsum : nodeX d + nodeY d ∈ I := by
    rw [← show quadraticCoordinate d X = nodeX d + nodeY d from aeval_X _]
    exact h
  have hmul : nodeX d * nodeY d ∈ I := by
    rw [node_product]
    change d ∈ (Spec.algebraMap V (NodeRing V d) W.centre).asIdeal
    rw [W.centre_base,he]
    exact hd
  have hxy : nodeX d ∈ I ∧ nodeY d ∈ I := by
    rcases W.centre.isPrime.mem_or_mem hmul with h'|h'
    · exact ⟨h',by simpa using I.sub_mem hsum h'⟩
    exact ⟨by simpa using I.sub_mem hsum h',h'⟩
  intro hs
  apply W.node_singular hxy.1 hxy.2 he z hz.symm
  let a := pullback.snd p ι
  let _ : Smooth (a.smoothLocus.ι ≫ a) := smoothLocus_openRestriction_smooth _
  exact actualNodal_smoothOpen_smoothAt a hn a.smoothLocus.ι ⟨z,hs⟩
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
