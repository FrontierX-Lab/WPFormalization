import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableForgetLast

/-! The original fieldwise unmarked-stability locus of a one-marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g : ℕ} (F : StableMarkedCurveFamily S g 1)

private abbrev P := actualPointedPrestableForgetLast (n := 0) F.prestable

/-- The points over which all actual algebraically closed fibres have finite automorphisms
after removal of the single original mark. -/
def actualForgetOnlyMarkStableLocus : Set S :=
  {s | ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
    y (IsLocalRing.closedPoint K) = s →
    Finite (MarkedFamilyIso (pullback.snd (P F).projection y) (pullback.snd (P F).projection y)
      (fibreMarks (P F) y) (fibreMarks (P F) y))}

/-- Membership in the original unmarked-stability locus is preserved by genuine base change. -/
theorem actualForgetOnlyMarkStableLocus_mem_cartesian
    {T : Scheme.{0}} (f : T ⟶ S) (t : T) (ht : f t ∈ actualForgetOnlyMarkStableLocus F) :
    t ∈ actualForgetOnlyMarkStableLocus (cartesianStableFamily F f) := by
  intro K _ _ y hy
  let E := iteratedCartesianMarkedIso (P F).projection f y (P F).marks (P F).section_eq
  have h : (y ≫ f) (IsLocalRing.closedPoint K) = f t := congrArg f hy
  have hf := ht K (y ≫ f) h
  let : Finite (MarkedFamilyIso (pullback.snd (P F).projection (y ≫ f))
    (pullback.snd (P F).projection (y ≫ f))
    (cartesianMarks (P F).projection (y ≫ f) (P F).marks (P F).section_eq)
    (cartesianMarks (P F).projection (y ≫ f) (P F).marks (P F).section_eq)) := hf
  exact Finite.of_injective E.automorphismEquiv E.automorphismEquiv.injective

/-- The image of an open contained in the pulled-back stability locus remains in the original
locus, by lifting each actual field test through the given open immersion. -/
theorem actualForgetOnlyMarkStableLocus_image_subset
    {T : Scheme.{0}} (f : T ⟶ S) [IsOpenImmersion f] (U : T.Opens)
    (hU : (U : Set T) ⊆ actualForgetOnlyMarkStableLocus (cartesianStableFamily F f)) :
    (f ''ᵁ U : Set S) ⊆ actualForgetOnlyMarkStableLocus F := by
  rintro z ⟨t, ht, rfl⟩ K _ _ y hy
  let x := IsLocalRing.closedPoint K
  have hr : Set.range y ⊆ Set.range f := by
    rintro _ ⟨w, rfl⟩
    exact ⟨t, ((congrArg y (Subsingleton.elim w x)).trans hy).symm⟩
  let k := IsOpenImmersion.lift f y hr
  have hk : k ≫ f = y := IsOpenImmersion.lift_fac _ _ _
  have hkt : k x = t := f.injective
    ((congrArg (fun s : Spec (CommRingCat.of K) ⟶ S => s x) hk).trans hy)
  have hf := hU ht K k hkt
  let E := iteratedCartesianMarkedIso (P F).projection f k (P F).marks (P F).section_eq
  have hE : Finite (MarkedFamilyIso (pullback.snd (P F).projection (k ≫ f))
    (pullback.snd (P F).projection (k ≫ f)) (fibreMarks (P F) (k ≫ f))
    (fibreMarks (P F) (k ≫ f))) := by
    exact E.automorphismEquiv.finite_iff.mp hf
  exact hk ▸ hE

/-- The original prestable family after forgetting the only mark is stable along any
actual base morphism whose field tests all land in the original stability locus. -/
theorem actualForgetOnlyMark_geometricAutomorphisms_of_locus
    {T : Scheme.{0}} (a : T ⟶ S)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ T),
      (y ≫ a) (IsLocalRing.closedPoint K) ∈ actualForgetOnlyMarkStableLocus F) :
    HasFiniteGeometricAutomorphisms
      (actualPointedPrestableForgetLast (n := 0) (cartesianStableFamily F a).prestable) := by
  intro K _ _ y
  let E := iteratedCartesianMarkedIso (P F).projection a y (P F).marks (P F).section_eq
  have hf := (h K y) K (y ≫ a) rfl
  let : Finite (MarkedFamilyIso (pullback.snd (P F).projection (y ≫ a))
    (pullback.snd (P F).projection (y ≫ a))
    (cartesianMarks (P F).projection (y ≫ a) (P F).marks (P F).section_eq)
    (cartesianMarks (P F).projection (y ≫ a) (P F).marks (P F).section_eq)) := hf
  exact Finite.of_injective E.automorphismEquiv E.automorphismEquiv.injective

/-- An actual morphism with image contained in the locus defines the original unmarked stable
family after that Cartesian base change. -/
def actualForgetOnlyMarkStableFamily_of_range {T : Scheme.{0}} (a : T ⟶ S)
    (h : Set.range a ⊆ actualForgetOnlyMarkStableLocus F) : StableMarkedCurveFamily T g 0 :=
  ⟨_, actualForgetOnlyMark_geometricAutomorphisms_of_locus F a
    (fun K _ _ y => h ⟨y (IsLocalRing.closedPoint K), rfl⟩)⟩

/-- Once actual open neighbourhoods lie in the fieldwise locus, it is open on the original base. -/
theorem actualForgetOnlyMarkStableLocus_isOpen_of_neighbourhood
    (h : ∀ z ∈ actualForgetOnlyMarkStableLocus F, ∃ U : S.Opens,
      z ∈ U ∧ (U : Set S) ⊆ actualForgetOnlyMarkStableLocus F) :
    IsOpen (actualForgetOnlyMarkStableLocus F) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨U, hzU, hU⟩ := h z hz
  exact ⟨U, hU, U.isOpen, hzU⟩

end WP.AlgebraicGeometry.MarkedCurves
