import Papers.WP.Proof.AlgebraicGeometry.ActualOpenProductOverlap

/-! Partial contraction of a conic smoothing onto the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalCohomology
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

local notation "Y" => BaseChange.Fibre K R ρ
local notation "A" => BaseChange.AffineQuotient K R ρ
local notation "p" => BaseChange.structureMorphism K R ρ
local notation "a" => BaseChange.scalarValue K R ρ
local notation "q" => BaseChange.quotientChart K R ρ
local notation "W" => BaseChange.polynomialChart K R ρ
local notation "H" => RelativeP1.polynomialChart K R ρ
local notation "L" => RelativeP1.Line K R ρ
variable (τ : Polynomial K →+* R)
    (h : RelativeP1.coefficientMap K R τ = RelativeP1.coefficientMap K R ρ)


local notation "u" => left K R ρ τ h
local notation "v" => right K R ρ τ h
local notation "proj" => projection K R ρ τ h
local notation "N" => near K R ρ
local notation "F" => far K R ρ τ h
local notation "W'" => BaseChange.polynomialChart K R τ false

open WP.Geometry.Prestable
local notation "b" => BaseChange.scalarValue K R τ
local notation "T" => Spec (CommRingCat.of R)
local notation "E" => Spec (CommRingCat.of (Polynomial R))

open WP.AlgebraicGeometry.CurveGenus

theorem projection_acyclic : FibreAcyclic (proj) := by
  have he : IsPullback (overlapMorphism R false) (overlapMorphism R true)
      (W' ≫ F) (W false ≫ N) := by
    rw [far_affine, near_affine]
    exact (overlap_isPullback K R ρ).flip
  obtain ⟨f, g, hfg, hf, hg⟩ := product_overlap (N) (F) (W false) (W') _ _ he
  exact acyclic_union _ (overRight K R ρ τ h) (overLeft K R ρ τ h)
    (overRight_acyclic K R ρ τ h) (overLeft_acyclic K R ρ τ h)
    (fun x => (covers K R ρ τ h x).symm) f g hfg (laurent_difference f g _ _ hf hg)

theorem fibre_h1 {M : Type} [Field M] (y : Spec (CommRingCat.of M) ⟶ T) :
    Subsingleton (nativeStructureCohomology (pullback.snd (proj) y) 1) :=
  projection_acyclic K R ρ τ h y _ _ (IsPullback.of_hasPullback _ _)

theorem prestable_fibre {M : Type} [Field M] (y : Spec (CommRingCat.of M) ⟶ T) :
    PrestableFieldFibre (pullback.snd (proj) y) 0 where
  proper := by
    have := projection_proper K R ρ τ h
    infer_instance
  dimension := fibre_dimension K R ρ τ h y
  constants := fibre_constants K R ρ τ h y
  finiteH1 := by
    have := fibre_h1 K R ρ τ h y
    refine ⟨⟨∅, ?_⟩⟩
    ext x
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot,
      Submodule.mem_top, iff_true]
    exact Subsingleton.elim x 0
  genus := by
    have := fibre_h1 K R ρ τ h y
    exact Module.finrank_zero_of_subsingleton
  nodal := projection_nodal K R ρ τ h M y

/-- A two-parameter genus-zero smoothing with five actual smooth disjoint marks. -/
def prestable (ha : IsUnit (a - 1)) (hb : IsUnit (b - 1)) (hab : IsUnit (a * b - 1)) :
    PointedPrestableFamily (T) 0 5 where
  curve := total K R ρ τ h
  projection := proj
  proper := projection_proper K R ρ τ h
  flat := projection_flat K R ρ τ h
  lfp := projection_finite_presentation K R ρ τ h
  connected := projection_connected K R ρ τ h
  reduced := projection_reduced K R ρ τ h
  geometricFibres _ _ y := prestable_fibre K R ρ τ h y
  marks := marks K R ρ τ h
  section_eq := section_eq K R ρ τ h
  disjoint := disjoint K R ρ τ h ha hb hab
  smoothMarks := smoothMarks K R ρ τ h

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
