import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOverlapCompositeGround

/-! The transition units of the original framed coefficient modules restrict
along the actual structure-sheaf maps of the original affine overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  {x y z : X} (F : ActualRelativeCanonicalModuleFrame p x)
  (G : ActualRelativeCanonicalModuleFrame p y) (H : ActualRelativeCanonicalModuleFrame p z)
  {W V : X.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen V)
  (i : W ≤ F.originalOpen) (j : W ≤ G.originalOpen) (k : W ≤ H.originalOpen)
  (h : V ≤ W)

private abbrev groundOn (p : X ⟶ Spec (CommRingCat.of R)) (hW : IsAffineOpen W) :=
  actualAffineMapAlgebra (hW.fromSpec ≫ p)

private abbrev chartOn (F : ActualRelativeCanonicalModuleFrame p x) (hW : IsAffineOpen W)
    (i : W ≤ F.originalOpen) := actualAffineMapAlgebra (F.fromAffineOpen hW i)

private theorem groundTower (hW : IsAffineOpen W) (i : W ≤ F.originalOpen) :
    letI := F.ground
    letI := chartOn F hW i
    letI := groundOn p hW
    IsScalarTower R F.ring Γ(X, W) := by
  let := F.ground
  let := chartOn F hW i
  let := groundOn p hW
  apply IsScalarTower.of_algebraMap_eq'
  have hc := Spec.preimage_comp (F.fromAffineOpen hW i) (F.toOriginal ≫ p)
  rw [← Category.assoc, F.fromAffineOpen_comp, F.projection_eq, Spec.preimage_map] at hc
  exact congrArg CommRingCat.Hom.hom hc

private theorem chartEtale (hW : IsAffineOpen W) (i : W ≤ F.originalOpen) :
    letI := chartOn F hW i
    Algebra.Etale F.ring Γ(X, W) :=
  actualAffineMapAlgebra_etale (F.fromAffineOpen hW i)

/-- The change of frame is the original comparison of affine canonical
modules over the ring of this actual affine open. -/
def transition : Γ(X, W)ˣ :=
  letI := F.ground
  letI := G.ground
  letI := groundOn p hW
  letI := chartOn F hW i
  letI := chartOn G hW j
  letI := F.groundTower hW i
  letI := G.groundTower hW j
  letI := F.chartEtale hW i
  letI := G.chartEtale hW j
  F.line.extensionTransition G.line F.frame G.frame

/-- The comparison of an actual frame with itself is the identity unit. -/
theorem transition_refl : F.transition F hW i i = 1 := by
  let := F.ground
  let := groundOn p hW
  let := chartOn F hW i
  let := F.groundTower hW i
  let := F.chartEtale hW i
  exact F.line.extensionTransition_refl F.frame

/-- The unit for the direct comparison is the product of the units for
the successive comparisons on the same actual affine open. -/
theorem transition_trans :
    F.transition G hW i j * G.transition H hW j k = F.transition H hW i k := by
  let := F.ground
  let := G.ground
  let := H.ground
  let := groundOn p hW
  let := chartOn F hW i
  let := chartOn G hW j
  let := chartOn H hW k
  let := F.groundTower hW i
  let := G.groundTower hW j
  let := H.groundTower hW k
  let := F.chartEtale hW i
  let := G.chartEtale hW j
  let := H.chartEtale hW k
  exact F.line.extensionTransition_trans G.line H.line F.frame G.frame H.frame

private theorem subopenChartTower :
    letI := chartOn F hW i
    letI := actualAffineMapAlgebra (actualAffineSubopenMap hW hV h)
    letI := chartOn F hV (h.trans i)
    IsScalarTower F.ring Γ(X, W) Γ(X, V) := by
  have hc := actualAffineMapAlgebra_compTower (F.fromAffineOpen hW i)
    (actualAffineSubopenMap hW hV h)
  rw [F.fromAffineOpen_subopen] at hc
  exact hc

private theorem subopenGroundTower :
    letI := groundOn p hW
    letI := actualAffineMapAlgebra (actualAffineSubopenMap hW hV h)
    letI := groundOn p hV
    IsScalarTower R Γ(X, W) Γ(X, V) := by
  have hc := actualAffineMapAlgebra_groundTower (p := p) hW.fromSpec
    (actualAffineSubopenMap hW hV h)
  rw [actualAffineSubopenMap_comp] at hc
  exact hc

/-- Actual restriction of the original affine section is the transition
on the smaller original open. -/
theorem transition_restrict :
    (X.presheaf.map (homOfLE h).op) (F.transition G hW i j : Γ(X, W)) =
      (F.transition G hV (h.trans i) (h.trans j) : Γ(X, V)) := by
  let := F.ground
  let := G.ground
  let := groundOn p hW
  let := groundOn p hV
  let := chartOn F hW i
  let := chartOn G hW j
  let := chartOn F hV (h.trans i)
  let := chartOn G hV (h.trans j)
  let := actualAffineMapAlgebra (actualAffineSubopenMap hW hV h)
  let := F.groundTower hW i
  let := G.groundTower hW j
  let := F.groundTower hV (h.trans i)
  let := G.groundTower hV (h.trans j)
  let := subopenGroundTower (p := p) hW hV h
  let := F.subopenChartTower hW hV i h
  let := G.subopenChartTower hW hV j h
  let := F.chartEtale hW i
  let := G.chartEtale hW j
  let := F.chartEtale hV (h.trans i)
  let := G.chartEtale hV (h.trans j)
  let := actualAffineMapAlgebra_etale (actualAffineSubopenMap hW hV h)
  have hmap : algebraMap Γ(X, W) Γ(X, V) = (X.presheaf.map (homOfLE h).op).hom := by
    change (Spec.preimage (actualAffineSubopenMap hW hV h)).hom = _
    rw [actualAffineSubopenMap_eq_Spec_map hW hV h, Spec.preimage_map]
  change (X.presheaf.map (homOfLE h).op).hom _ = _
  rw [← hmap]
  exact F.line.extensionTransition_restrict G.line F.frame G.frame

/-- The actual refined affine canonical presentation on an original affine subopen. -/
def overlapCanonicalLine (hW : IsAffineOpen W) (i : W ≤ F.originalOpen) :
    letI := groundOn p hW
    ActualRelativeAffineCanonicalLine R Γ(X, W) :=
  letI := F.ground
  letI := groundOn p hW
  letI := chartOn F hW i
  letI := F.groundTower hW i
  letI := F.chartEtale hW i
  F.line.affineRestriction

/-- The original normalizing vector is transported by the actual affine
restriction of the canonical presentation. -/
def overlapCanonicalFrame (hW : IsAffineOpen W) (i : W ≤ F.originalOpen) :
    letI := groundOn p hW
    Γ(X, W) ≃ₗ[Γ(X, W)] (F.overlapCanonicalLine hW i).coefficientModule :=
  letI := F.ground
  letI := groundOn p hW
  letI := chartOn F hW i
  letI := F.groundTower hW i
  letI := F.chartEtale hW i
  ActualRelativeAffineCanonicalLine.extensionFrame F.frame ≪≫ₗ F.line.affineRestrictionIso.val

/-- The actual overlap unit is the coefficient of the comparison between
the genuine restricted affine presentations in their normalized frames. -/
theorem transition_overlapCoefficient (hW : IsAffineOpen W) (i : W ≤ F.originalOpen)
    (j : W ≤ G.originalOpen) :
    letI := groundOn p hW
    (F.transition G hW i j : Γ(X, W)) =
      (G.overlapCanonicalFrame hW j).symm
        (((F.overlapCanonicalLine hW i).compare (G.overlapCanonicalLine hW j)).val
          ((F.overlapCanonicalFrame hW i) 1)) :=
  rfl

/-- The actual ground algebra of the overlap factors through this chart. -/
theorem overlapGroundTower (hW : IsAffineOpen W) (i : W ≤ F.originalOpen) :
    letI := F.ground
    letI := actualAffineMapAlgebra (F.fromAffineOpen hW i)
    letI := actualAffineMapAlgebra (hW.fromSpec ≫ p)
    IsScalarTower R F.ring Γ(X, W) :=
  F.groundTower hW i

/-- The actual coefficient map to the original affine overlap is étale. -/
theorem overlapEtale (hW : IsAffineOpen W) (i : W ≤ F.originalOpen) :
    letI := actualAffineMapAlgebra (F.fromAffineOpen hW i)
    Algebra.Etale F.ring Γ(X, W) :=
  F.chartEtale hW i

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
