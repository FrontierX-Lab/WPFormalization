import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicGeometricCharts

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

/-- Joining two universally preconnected opens along a common section. -/
theorem connected_of_two {D S U V : Scheme.{0}} (r : D ⟶ S)
    (i : U ⟶ D) (j : V ⟶ D) (s : S ⟶ D) (hs : s ≫ r = 𝟙 _)
    (hi : GeoPreconnected (i ≫ r)) (hj : GeoPreconnected (j ≫ r))
    (hi' : Set.range s ⊆ Set.range i) (hj' : Set.range s ⊆ Set.range j)
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) : GeometricallyConnected r := by
  constructor
  intro M _ y Z f g e
  have hys : (y ≫ s) ≫ r = 𝟙 _ ≫ y := by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  let x := e.lift (y ≫ s) (𝟙 _) hys (IsLocalRing.closedPoint M)
  have hx : f x ∈ Set.range s := by
    refine ⟨y (IsLocalRing.closedPoint M), ?_⟩
    exact congrArg (fun k : Spec (CommRingCat.of M) ⟶ D => k (IsLocalRing.closedPoint M))
      (e.lift_fst _ _ hys).symm
  have : PreconnectedSpace ↥(pullback f i) :=
    hi y _ _ ((IsPullback.of_hasPullback f i).flip.paste_vert e)
  have : PreconnectedSpace ↥(pullback f j) :=
    hj y _ _ ((IsPullback.of_hasPullback f j).flip.paste_vert e)
  have he : Set.range (pullback.fst f i) ∪ Set.range (pullback.fst f j) = Set.univ := by
    rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall (fun t => hc (f t))
  refine @ConnectedSpace.mk _ _ (preconnectedSpace_iff_univ.mpr ?_) ⟨x⟩
  rw [← he]
  refine IsPreconnected.union x ?_ ?_ (isPreconnected_range (pullback.fst f i).continuous)
    (isPreconnected_range (pullback.fst f j).continuous)
  · rw [Scheme.Pullback.range_fst]
    exact hi' hx
  rw [Scheme.Pullback.range_fst]
  exact hj' hx

theorem projection_connected : GeometricallyConnected (proj) := by
  apply connected_of_two _ (overLeft K R ρ τ h) (overRight K R ρ τ h) (onCentre K R ρ τ h)
    (section_eq K R ρ τ h 2) (overLeft_preconnected K R ρ τ h)
    (overRight_preconnected K R ρ τ h) _ _ (covers K R ρ τ h)
  · rintro _ ⟨x, rfl⟩
    unfold overLeft
    rw [Scheme.Pullback.range_fst]
    exact ⟨value R 1 x, congrArg (fun g => g x) (onCentre_left K R ρ τ h).symm⟩
  · rintro _ ⟨x, rfl⟩
    unfold overRight
    rw [Scheme.Pullback.range_fst]
    exact ⟨value R 1 x, congrArg (fun g => g x) (onCentre_right K R ρ τ h).symm⟩

theorem fibre_constants {M : Type} [Field M] (y : Spec (CommRingCat.of M) ⟶ T) :
    Function.Bijective (GroundSections.constants (pullback.snd (proj) y)) := by
  have := projection_proper K R ρ τ h
  have := projection_connected K R ρ τ h
  have := projection_reduced K R ρ τ h
  have : ConnectedSpace ↥(pullback (proj) y) :=
    GeometricallyConnected.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback _ _)
  have : IsReduced (pullback (proj) y) :=
    GeometricallyReduced.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)
  let e := pullback.lift (y ≫ marks K R ρ τ h 0) (𝟙 _) (by
    rw [Category.assoc, section_eq, Category.comp_id, Category.id_comp] :
      (y ≫ marks K R ρ τ h 0) ≫ proj = 𝟙 _ ≫ y)
  exact WP.AlgebraicGeometry.actualProperReducedConnected_constants _ e (pullback.lift_snd _ _ _)

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
