import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicProductDisjointMarks
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageNodalChartCover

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

private theorem on_open {D Z S : Scheme.{0}} (r : Z ⟶ S) (t : D ⟶ Z)
    [IsOpenImmersion t] (hr : HasActualNodalFieldFibres r) : HasActualNodalFieldFibres (t ≫ r) := by
  intro M _ y
  let j := actualScalarChartMap y r (t ≫ r) t rfl
  have : IsOpenImmersion j := MorphismProperty.of_isPullback
    (actualScalarChartMap_isPullback y r _ t rfl).flip inferInstance
  let w := (pullbackSymmetry (t ≫ r) y).hom ≫ j ≫ (pullbackSymmetry y r).hom
  have : IsOpenImmersion w := by unfold w; infer_instance
  have he : w ≫ pullback.snd r y = pullback.snd (t ≫ r) y := by
    unfold w
    rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd]
    unfold j
    rw [actualScalarChartMap_fst, pullbackSymmetry_hom_comp_fst]
  rw [← he]
  exact atWorstNodal_openImmersion _ _ (hr M y)

private theorem on_cover {D S : Scheme.{0}} (r : D ⟶ S) (V : D.OpenCover)
    (hr : ∀ i, HasActualNodalFieldFibres (V.f i ≫ r)) : HasActualNodalFieldFibres r := by
  intro M _ y x
  obtain ⟨i, z, hz⟩ := V.exists_eq ((pullback.fst r y) x)
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (pullback.fst r y) (V.f i)) x z hz.symm
  let t := pullback.fst (pullback.fst r y) (V.f i)
  let e := (IsPullback.of_hasPullback (pullback.fst r y) (V.f i)).flip.paste_vert
    (IsPullback.of_hasPullback r y)
  have he : AtWorstNodal (t ≫ pullback.snd r y) :=
    atWorstNodal_transport e.isoPullback.symm _ e.isoPullback_inv_snd (hr i M y)
  rcases he w with hs | hn
  · obtain ⟨U, j, hj, s, hs, hd⟩ := hs
    exact Or.inl ⟨U, j ≫ t, inferInstance, s, by rw [Scheme.Hom.comp_apply, hs, hw],
      by rw [Category.assoc]; exact hd⟩
  obtain ⟨c⟩ := hn
  have := c.curveEtale
  exact Or.inr ⟨{
    U := c.U
    toCurve := c.toCurve ≫ t
    toNode := c.toNode
    curveEtale := inferInstance
    nodeEtale := c.nodeEtale
    point := c.point
    curve_point := by rw [Scheme.Hom.comp_apply, c.curve_point, hw]
    origin_point := c.origin_point
    ground_square := by rw [Category.assoc]; exact c.ground_square }⟩

theorem conic_nodal : HasActualNodalFieldFibres (p) := by
  intro M _ y
  let e := iteratedPullbackIso (ProjectiveSmoothing.structureMorphism K)
    (BaseChange.fieldPoint K R ρ) y
  have he := iteratedPullbackIso_snd (ProjectiveSmoothing.structureMorphism K)
    (BaseChange.fieldPoint K R ρ) y
  apply atWorstNodal_transport e.symm _ (by rw [Iso.symm_hom, Iso.inv_comp_eq]; exact he.symm)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (y ≫ BaseChange.fieldPoint K R ρ)
  rw [← hφ]
  exact field_atWorstNodal K M φ.hom

theorem projection_nodal : HasActualNodalFieldFibres (proj) := by
  apply on_cover _ (opens K R ρ τ h)
  intro i
  change Bool at i
  cases i
  · change HasActualNodalFieldFibres (overLeft K R ρ τ h ≫ proj)
    rw [projection_right, ← Category.assoc]
    have := overLeft_open K R ρ τ h
    exact on_open _ _ (conic_nodal K R τ)
  change HasActualNodalFieldFibres (overRight K R ρ τ h ≫ u ≫ p)
  rw [← Category.assoc]
  have := overRight_open K R ρ τ h
  exact on_open _ _ (conic_nodal K R ρ)

theorem projection_reduced : GeometricallyReduced (proj) :=
  geometricallyReduced_of_actualNodalFieldFibres _ (projection_nodal K R ρ τ h)

theorem fibre_dimension {M : Type} [Field M] (y : Spec (CommRingCat.of M) ⟶ T) :
    topologicalKrullDim ↥(pullback (proj) y) = 1 := by
  have := projection_proper K R ρ τ h
  let e := pullback.lift (y ≫ marks K R ρ τ h 0) (𝟙 _) (by
    rw [Category.assoc, section_eq, Category.comp_id, Category.id_comp] :
      (y ≫ marks K R ρ τ h 0) ≫ proj = 𝟙 _ ≫ y)
  have : Nonempty ↥(pullback (proj) y) := ⟨e (IsLocalRing.closedPoint M)⟩
  exact actualProperNodalFieldFibre_dimension_eq_one _ (projection_nodal K R ρ τ h) y

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
