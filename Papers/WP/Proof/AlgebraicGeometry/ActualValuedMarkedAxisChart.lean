import Papers.WP.Proof.AlgebraicGeometry.ActualValuedMarkedAffineAxis

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

variable {p : S ⟶ Spec (CommRingCat.of R)} {s t : Spec (CommRingCat.of R) ⟶ S}

/-- A coordinate around a section taken to zero. -/
structure AxisChart (p : S ⟶ B) (s : B ⟶ S) where
  src : Scheme.{0}
  inc : src ⟶ S
  coord : src ⟶ A
  lift : B ⟶ src
  open_inc : IsOpenImmersion inc
  open_coord : IsOpenImmersion coord
  base : coord ≫ axis R = inc ≫ p
  fac : lift ≫ inc = s
  zero : lift ≫ coord = value (0 : R)

attribute [instance] AxisChart.open_inc AxisChart.open_coord

namespace AxisChart

theorem recenter (i : T ⟶ S) [IsOpenImmersion i] (c : T ⟶ A) [IsOpenImmersion c]
    (h : c ≫ axis R = i ≫ p) {w : B ⟶ T} (hw : w ≫ i = s) {r : R}
    (hr : w ≫ c = value r) : Nonempty (AxisChart p s) := by
  refine ⟨⟨T, i, c ≫ (translate (-r)).hom, w, inferInstance, inferInstance, ?_, hw, ?_⟩⟩
  · rw [Category.assoc, translate_base, h]
  rw [← Category.assoc, hr, translate_value, add_neg_cancel]

variable (F : AxisChart p s)

include F in
theorem section_eq : s ≫ p = 𝟙 _ := by
  rw [← F.fac, Category.assoc, ← F.base, ← Category.assoc, F.zero, value_base]

include F in
theorem restrict (i : T ⟶ S) [IsOpenImmersion i] {w : B ⟶ T} (hw : w ≫ i = s) :
    Nonempty (AxisChart (i ≫ p) w) := by
  let v := pullback.lift w F.lift (hw.trans F.fac.symm)
  let j := pullback.fst i F.inc
  let k := pullback.snd i F.inc
  have he : j ≫ i = k ≫ F.inc := pullback.condition
  refine ⟨⟨_, j, k ≫ F.coord, v, inferInstance, inferInstance, ?_, pullback.lift_fst _ _ _, ?_⟩⟩
  · rw [Category.assoc, F.base, ← Category.assoc, ← he, Category.assoc]
  rw [← Category.assoc, show v ≫ k = F.lift from pullback.lift_snd _ _ _, F.zero]

theorem collision [IsLocalRing R] (ht : t ≫ p = 𝟙 _)
    (he : t (IsLocalRing.closedPoint R) = s (IsLocalRing.closedPoint R)) :
    ∃ (u : B ⟶ F.src) (x : R), u ≫ F.inc = t ∧ u ≫ F.coord = value x := by
  obtain ⟨u, hu⟩ := lift_local F.inc t (by
    rw [he]
    exact ⟨_, congrArg (fun f => f (IsLocalRing.closedPoint R)) F.fac⟩)
  obtain ⟨x, hx⟩ := value_of_section (u ≫ F.coord) (by
    rw [Category.assoc, F.base, ← Category.assoc, hu, ht])
  exact ⟨u, x, hu, hx⟩

variable [IsSeparated p]

def away (F : AxisChart p s) : S.Opens :=
  let _ : IsClosedImmersion (s ≫ p) := by rw [F.section_eq]; infer_instance
  let _ : IsClosedImmersion s := IsClosedImmersion.of_comp _ p
  ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem cover (x : S) : x ∈ Set.range F.inc ∨ x ∈ Set.range F.away.ι := by
  rw [Scheme.Opens.range_ι]
  by_cases hx : x ∈ Set.range s
  · obtain ⟨y, rfl⟩ := hx
    exact Or.inl ⟨_, congrArg (fun f => f y) F.fac⟩
  exact Or.inr hx

theorem away_eq :
    F.inc ⁻¹ᵁ F.away.ι.opensRange = F.coord ⁻¹ᵁ PrimeSpectrum.basicOpen (X : R[X]) := by
  ext x
  change F.inc x ∈ Set.range F.away.ι ↔ X ∉ (F.coord x).asIdeal
  rw [Scheme.Opens.range_ι, value_zero_iff]
  change F.inc x ∉ Set.range s ↔ _
  rw [← congrArg (fun f : B ⟶ S => Set.range f) F.fac, ← F.zero]
  apply not_congr
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, congrArg F.coord (F.inc.isOpenEmbedding.injective hz)⟩
  rintro ⟨z, hz⟩
  exact ⟨z, congrArg F.inc (F.coord.isOpenEmbedding.injective hz)⟩

end AxisChart

end WP.AlgebraicGeometry.MarkedCurves.SepTree
