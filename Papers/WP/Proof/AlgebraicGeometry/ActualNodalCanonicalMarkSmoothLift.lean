import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodalMarkNormalization
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIntrinsicIncidenceStandard
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualNodeLaurentSmoothDimensionOne
import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianSmoothAtEtaleDescent

/-! The canonical node mark has an actual Laurent smooth lift, compatible with étale comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualCanonicalMarkSmoothOriginalRing {B : Type} [CommRing B] (u w : B) :
    CommRing (OriginalRing u w) := inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

variable {B : Type} [CommRing B] (u w : B)
private abbrev A := OriginalRing u w
private abbrev D := Module.Dual (A u w) (MarkedNodeIdeal u w)
private abbrev P := intrinsicSymmetricProj (A u w) (D u w)
private abbrev p := intrinsicSymmetricProj_toBase (A u w) (D u w) ≫ relativeAffineNodeProjection (u * w)
private abbrev L := Spec (CommRingCat.of (LaurentPolynomial B))

/-- The genuine Laurent open in the intrinsic projectivization, via the
same actual graded incidence comparison. -/
def markedNodeIntrinsicLaurentOpen : L (B := B) ⟶ P u w :=
  expandedMarkChart u w ≫ (expandedIncidenceProjIso u w).hom ≫ (markedNodeIntrinsicIncidenceIso u w).inv

instance : IsOpenImmersion (markedNodeIntrinsicLaurentOpen u w) := by
  unfold markedNodeIntrinsicLaurentOpen
  infer_instance

/-- The literal Laurent open retains the same projection to the node coefficients. -/
theorem markedNodeIntrinsicLaurentOpen_over :
    markedNodeIntrinsicLaurentOpen u w ≫ p u w = expandedMarkChart u w ≫ expandedProjection u w := by
  let j := markedNodeIntrinsicIncidenceIso u w
  let k := expandedIncidenceProjIso u w
  let n := markedNodeIncidenceProj_toOriginal u w
  let g := relativeAffineNodeProjection (u * w)
  have hj : j.hom ≫ n = intrinsicSymmetricProj_toBase (A u w) (D u w) :=
    markedNodeIntrinsicIncidenceIso_over u w
  have hk : k.hom ≫ n = contraction u w := expandedIncidenceProjIso_toOriginal u w
  change (expandedMarkChart u w ≫ k.hom ≫ j.inv) ≫
    intrinsicSymmetricProj_toBase (A u w) (D u w) ≫ g = _
  rw [← hj]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc k.hom, hk]
  rfl

/-- Every point of the intrinsic canonical mark lifts to the original Laurent overlap. -/
theorem markedNodeIntrinsicLaurentOpen_lifts (x : Spec (CommRingCat.of B)) :
    ∃ z, markedNodeIntrinsicLaurentOpen u w z = markedNodeIntrinsicProjCanonicalMark u w x := by
  let j := markedNodeIntrinsicIncidenceIso u w
  let k := expandedMarkChart u w ≫ (expandedIncidenceProjIso u w).hom
  have h : j.hom (markedNodeIntrinsicProjCanonicalMark u w x) ∈ k.opensRange := by
    rw [expandedMarkChart_incidence_opensRange]
    exact markedNodeIntrinsicCanonicalMark_mem_incidenceOverlap u w x
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  change j.inv (k z) = _
  rw [hz]
  change (j.hom ≫ j.inv) (markedNodeIntrinsicProjCanonicalMark u w x) = _
  rw [Iso.hom_inv_id]
  rfl

/-- An actual common étale lift of the canonical node mark lies in the smooth
locus of the original expanded curve over its original point base. -/
theorem actual_mem_smoothLocus_of_canonicalNodalMarkLift {Y E Q : Scheme.{0}}
    [IsLocallyNoetherian Y] (q : E ⟶ Y) [LocallyOfFinitePresentation q]
    (v : Spec (CommRingCat.of B) ⟶ Y) [Etale v]
    (f : Q ⟶ E) [Etale f] (e : Q ⟶ P u w) [Etale e]
    (hGround : f ≫ q = e ≫ p u w ≫ v)
    (x : Spec (CommRingCat.of B)) (z : Q)
    (hz : e z = markedNodeIntrinsicProjCanonicalMark u w x) :
    f z ∈ q.smoothLocus := by
  let j := markedNodeIntrinsicLaurentOpen u w
  obtain ⟨l, hl⟩ := markedNodeIntrinsicLaurentOpen_lifts u w x
  obtain ⟨m, hm, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := j) z l (hz.trans hl.symm)
  let a := pullback.fst e j
  let b := pullback.snd e j
  let : Etale a := inferInstance
  let : Etale b := inferInstance
  let : Etale (a ≫ f) := inferInstance
  let : SmoothOfRelativeDimension 0 b := (Etale.iff_smoothOfRelativeDimension_zero b).mp inferInstance
  let : SmoothOfRelativeDimension 0 v := (Etale.iff_smoothOfRelativeDimension_zero v).mp inferInstance
  let : SmoothOfRelativeDimension 1 (j ≫ p u w) := by
    rw [markedNodeIntrinsicLaurentOpen_over]
    exact expandedMarkChart_smoothOfRelativeDimensionOne u w
  let : SmoothOfRelativeDimension 1 ((a ≫ f) ≫ q) := by
    rw [Category.assoc, hGround, ← Category.assoc a e, pullback.condition (f := e) (g := j), Category.assoc, ← Category.assoc b]
    exact inferInstanceAs (SmoothOfRelativeDimension ((0 + 1) + 0) ((b ≫ (j ≫ p u w)) ≫ v))
  have hSmooth := actual_mem_smoothLocus_of_etale_relativeOne q (a ≫ f) m
  change f (a m) ∈ q.smoothLocus at hSmooth
  rwa [hm] at hSmooth

end WP.AlgebraicGeometry.MarkedCurves
