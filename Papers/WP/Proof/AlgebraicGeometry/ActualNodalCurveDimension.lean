import Papers.WP.Proof.AlgebraicGeometry.ActualCurveDimensionCharts
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The actual geometric nodal condition bounds the original curve dimension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

/-- The actual affine polynomial line has Krull dimension at most one. -/
theorem actualPolynomialLine_dimensionLeOne (K : Type) [Field K] :
    topologicalKrullDim (Spec (CommRingCat.of (Polynomial K))) ≤ 1 := by
  change topologicalKrullDim (PrimeSpectrum (Polynomial K)) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← Nat.cast_one, ← Ring.krullDimLE_iff]
  infer_instance

/-- The genuine standard affine node has dimension at most one, via its
actual finite surjective normalization and both polynomial components. -/
theorem actualNodeModel_dimensionLeOne (K : Type) [Field K] :
    topologicalKrullDim (NodeModel K) ≤ 1 := by
  let ν := NodeBranchFinite.branchMorphism K
  let : IsProper ν := NodeBranchFinite.branchMorphism_proper K
  have hν : Function.Surjective ν :=
    (NodeBranchFinite.branch_ringHomIntegral K).comap_surjective (NodeBranchFinite.branchInclusion_injective K)
  apply actualScheme_dimensionLeOne_of_specializingSurj ν hν ν.isClosedMap.specializingMap
  apply actualScheme_dimensionLeOne_of_pointwiseGeneralizing
  intro x
  rcases NodeNormalization.branch_spectrum_cover K x with ⟨y, hy⟩ | ⟨y, hy⟩
  · let a := NodeBranchFinite.leftBranchMorphism K
    let : IsOpenImmersion a := NodeNormalization.leftBranch_openImmersion K
    exact ⟨_, a, y, hy, Flat.generalizingMap a, actualPolynomialLine_dimensionLeOne K⟩
  · let a := NodeBranchFinite.rightBranchMorphism K
    let : IsOpenImmersion a := NodeNormalization.rightBranch_openImmersion K
    exact ⟨_, a, y, hy, Flat.generalizingMap a, actualPolynomialLine_dimensionLeOne K⟩

/-- Smoothness of relative dimension one on a genuine field scheme bounds
its actual Krull dimension. -/
theorem actualSmoothDimensionOne_dimensionLeOne {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 f] :
    topologicalKrullDim X ≤ 1 := by
  apply actualScheme_dimensionLeOne_of_pointwiseGeneralizing
  intro x
  obtain ⟨U, hU, V, hV, hx, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have hTop : U = ⊤ := top_unique fun y _ => (Subsingleton.elim (f x) y) ▸ e hx
  subst U
  let R := Γ(Spec (CommRingCat.of K), ⊤)
  let : Field R := ((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField K)).toField
  obtain ⟨v, _, hv⟩ := h.exists_etale_mvPolynomial
  let P := MvPolynomial (Fin 1) R
  let a := Spec.map (CommRingCat.ofHom v)
  let : Etale a := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hv
  let d : Spec (CommRingCat.of P) ≅ Spec (CommRingCat.of (Polynomial R)) :=
    Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingEquiv.toCommRingCatIso.op
  have hLine : topologicalKrullDim (Spec (CommRingCat.of P)) ≤ 1 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ d.hom.homeomorph.isHomeomorph]
    exact actualPolynomialLine_dimensionLeOne R
  let z := hV.isoSpec.hom ⟨x, hx⟩
  have hz : hV.fromSpec z = x := by
    change hV.fromSpec (hV.isoSpec.hom ⟨x, hx⟩) = _
    rw [← Scheme.Hom.comp_apply, hV.isoSpec_hom_fromSpec]
    rfl
  exact ⟨_, hV.fromSpec, z, hz, Flat.generalizingMap hV.fromSpec, (actualEtale_dimension_le a).trans hLine⟩

/-- The original smooth-or-node condition bounds the actual Krull dimension
of the same curve. -/
theorem actualNodalCurve_dimensionLeOne {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) (h : AtWorstNodal f) :
    topologicalKrullDim X ≤ 1 := by
  apply actualScheme_dimensionLeOne_of_pointwiseGeneralizing
  intro x
  rcases h x with ⟨U, j, hj, z, hz, hs⟩ | hNode
  · let : IsOpenImmersion j := hj
    let : SmoothOfRelativeDimension 1 (j ≫ f) := hs
    exact ⟨U, j, z, hz, Flat.generalizingMap j, actualSmoothDimensionOne_dimensionLeOne (j ≫ f)⟩
  · obtain ⟨c⟩ := hNode
    let : Etale c.toCurve := c.curveEtale
    let : Etale c.toNode := c.nodeEtale
    exact ⟨c.U, c.toCurve, c.point, c.curve_point, Flat.generalizingMap c.toCurve,
      (actualEtale_dimension_le c.toNode).trans (actualNodeModel_dimensionLeOne K)⟩

end WP.AlgebraicGeometry
