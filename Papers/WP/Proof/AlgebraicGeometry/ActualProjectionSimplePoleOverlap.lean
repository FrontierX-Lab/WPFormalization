import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectionReciprocalCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePrincipalPartSpan
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechQuotientComparison

/-! Simple principal parts on the two actual inverse-image charts of a finite projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  (f : X ⟶ projectiveLine K)

private abbrev O (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev U (i : Bool) := f ⁻¹ᵁ O K i
private abbrev W := U f false ⊓ U f true
private abbrev coord (i : Bool) := f.app (O K i) (linePositivePowerChartCoordinate K i)
private abbrev t := actualPoleRestrict (show W f ≤ U f false from inf_le_left) (coord f false)
private abbrev u := actualPoleRestrict (show W f ≤ U f true from inf_le_right) (coord f true)

private def restrictGround {V Z : X.Opens} (h : Z ≤ V) :
    letI := actualOpenGroundAlgebra q V
    letI := actualOpenGroundAlgebra q Z
    Γ(X, V) →ₐ[K] Γ(X, Z) :=
  letI := actualOpenGroundAlgebra q V
  letI := actualOpenGroundAlgebra q Z
  { toRingHom := (actualPoleRestrict h).hom
    commutes' := fun a =>
      actualPoleRestrict_comp h le_top (WP.Geometry.GroundSections.constants q a) }

private theorem overlap_basicOpen (i : Bool) : X.basicOpen (coord f i) = W f := by
  change X.basicOpen (f.app (O K i) (linePositivePowerChartCoordinate K i)) = _
  rw [← Scheme.preimage_basicOpen]
  have h : (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K i) =
      (lineOverlap K).opensRange := by
    simpa only [pow_one] using linePositivePowerChartCoordinate_basicOpen K i Nat.zero_lt_one
  rw [h, lineOverlap_range, Scheme.Hom.preimage_inf]

private theorem clear_coordinate [IsFinite f] (i : Bool) (h : W f ≤ U f i) (z : Γ(X, W f)) :
    ∃ n : ℕ, ∃ x : Γ(X, U f i),
      actualPoleRestrict h x = (actualPoleRestrict h (coord f i)) ^ n * z := by
  let r := (actualPoleRestrict h).hom
  let : Algebra Γ(X, U f i) Γ(X, W f) := r.toAlgebra
  have hAff : IsAffineOpen (U f i) :=
    (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f
  let : IsLocalization.Away (coord f i) Γ(X, W f) :=
    hAff.isLocalization_of_eq_basicOpen (coord f i) (homOfLE h) (overlap_basicOpen f i).symm
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (Submonoid.powers (coord f i)) z
  obtain ⟨n, hn⟩ := b.property
  change z * r b.val = r a at hab
  rw [← hn, map_pow, mul_comm] at hab
  exact ⟨n, a, hab.symm⟩

/-- A simple-pole datum consists of two genuine numerator sections on the original
charts. Their denominators t − a and 1 − a·u differ by the transition unit t. -/
def actualProjectionSimplePoleOverlaps (G : Set K) : Set Γ(X, W f) :=
  letI := actualOpenGroundAlgebra q (W f)
  {w | ∃ a ∈ G, ∃ (x : Γ(X, U f false)) (y : Γ(X, U f true)),
    (t f - algebraMap K Γ(X, W f) a) * w =
      actualPoleRestrict inf_le_left x - t f * actualPoleRestrict inf_le_right y}

/-- Functions with simple pole data over the specified good coordinates span the
original Laurent overlap. Both pole and reciprocal charts are retained. -/
theorem actualProjectionSimplePoleOverlaps_span_top [IsFinite f] {G : Set K} (hG : G.Infinite) :
    letI := actualOpenGroundAlgebra q (W f)
    Submodule.span K (actualProjectionSimplePoleOverlaps q f G) = ⊤ := by
  let : Algebra K Γ(X, W f) := actualOpenGroundAlgebra q (W f)
  let : Algebra K Γ(X, U f false) := actualOpenGroundAlgebra q (U f false)
  let : Algebra K Γ(X, U f true) := actualOpenGroundAlgebra q (U f true)
  let r := restrictGround q (show W f ≤ U f false from inf_le_left)
  let s := restrictGround q (show W f ≤ U f true from inf_le_right)
  exact actualSimplePrincipalParts_span_top r.toLinearMap s.toLinearMap (t f) (u f)
    (actualFiniteProjection_reciprocalCoordinates f).2.2
    (clear_coordinate f false inf_le_left) (clear_coordinate f true inf_le_right) hG

private abbrev V (i : Fin 2) := U f (decide (i = 1))
private abbrev F := affineGroundStructureModuleSheaf q

private theorem cover : iSup (V f) = ⊤ := by
  have h : U f false ⊔ U f true = ⊤ := (actualFiniteProjection_reciprocalCoordinates f).1
  exact top_unique (h.ge.trans (sup_le (le_iSup (V f) 0) (le_iSup (V f) 1)))

set_option maxHeartbeats 1300000 in
-- The quotient uses the same structure sheaf scalars and its two actual affine restriction maps.
/-- The quotient by the two chart coboundaries, read in native structure H¹. -/
def actualProjectionOverlapQuotientEquivNative [IsFinite f] :
    ((F q).obj.obj (op (W f)) ⧸ LinearMap.range (actualTwoOpenDifference (F q) (U f)))
      ≃ₗ[K] nativeStructureCohomology q 1 :=
  actualTwoOpenCechQuotientEquivH1 (F q) (U f) ≪≫ₗ
    (actualFiniteOrderedCechHomologyOneEquivOpenCover (F q) (V f)).symm ≪≫ₗ
    actualFiniteOrderedCechHomologyOneEquivNativeStructure q (V f) (cover f)
      (fun i => (isAffineOpen_opensRange (linePolynomialChart K (decide (i = 1)))).preimage f)

/-- The native first cohomology class of an actual two-chart overlap function. -/
def actualProjectionOverlapNativeClass [IsFinite f] :
    letI := actualOpenGroundAlgebra q (W f)
    Γ(X, W f) →ₗ[K] nativeStructureCohomology q 1 :=
  (actualProjectionOverlapQuotientEquivNative q f).toLinearMap.comp
    (LinearMap.range (actualTwoOpenDifference (F q) (U f))).mkQ

/-- Simple poles in the good fibres span genuine H¹ with the original scalar action. -/
theorem actualProjectionSimplePoleClasses_span_top [IsFinite f] {G : Set K} (hG : G.Infinite) :
    Submodule.span K (actualProjectionOverlapNativeClass q f ''
      actualProjectionSimplePoleOverlaps q f G) = ⊤ := by
  let : Algebra K Γ(X, W f) := actualOpenGroundAlgebra q (W f)
  have hs : Function.Surjective (actualProjectionOverlapNativeClass q f) :=
    (actualProjectionOverlapQuotientEquivNative q f).surjective.comp
      (LinearMap.range (actualTwoOpenDifference (F q) (U f))).mkQ_surjective
  rw [← Submodule.map_span, actualProjectionSimplePoleOverlaps_span_top q f hG,
    Submodule.map_top, LinearMap.range_eq_top.mpr hs]

end WP.AlgebraicGeometry.MarkedCurves
