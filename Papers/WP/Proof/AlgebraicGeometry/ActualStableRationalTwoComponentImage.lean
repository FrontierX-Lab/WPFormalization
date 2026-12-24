import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedFieldTest

/-! Detecting the image of a family of selected charts on geometric points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n m : ℕ} {T : Scheme.{0}} {K : Type} [Field K]

theorem selected_iff_joint (D : StableMarkedCurveFamily T g n)
    (P : (Fin m ↪ Fin n) → Scheme.{0}) (p : ∀ i, P i ⟶ T)
    (hp : ∀ i {V : Scheme.{0}} (s : V ⟶ T),
      StaysStable i (cartesianStableFamily D s) ↔ Set.range s ⊆ Set.range (p i))
    {R : Scheme.{0}} (u : R ⟶ T) :
    (∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ R),
      ∃ i : Fin m ↪ Fin n, At i (cartesianStableFamily D u) y) ↔
    Set.range u ⊆ ⋃ i, Set.range (p i) := by
  classical
  constructor
  · intro h
    rintro _ ⟨x, rfl⟩
    let L := AlgebraicClosure (R.residueField x)
    let y := Spec.algebraMap (R.residueField x) L ≫ R.fromSpecResidueField x
    have hy (z : Spec (CommRingCat.of L)) : y z = x := R.fromSpecResidueField_apply x _
    obtain ⟨M, _, _, z, i, _, hi⟩ := choose_after D (Finset.univ : Finset (Fin m ↪ Fin n))
      (y ≫ u) (by
        intro M _ _ z
        obtain ⟨i, hi⟩ := h M (z ≫ y)
        refine ⟨i, Finset.mem_univ _, ?_⟩
        rw [← Category.assoc]
        exact (at_pullback_iff i D u (z ≫ y)).mp hi)
    refine Set.mem_iUnion.mpr ⟨i, (hp i _).mp hi ?_⟩
    exact ⟨IsLocalRing.closedPoint M, congrArg u (hy _)⟩
  intro h L _ _ y
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h ⟨y (IsLocalRing.closedPoint L), rfl⟩)
  have hh : Set.range (y ≫ u) ⊆ Set.range (p i) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint L)]
    exact hi
  have H := (hp i _).mpr hh L (𝟙 _)
  have e := (at_pullback_iff i D (y ≫ u) (𝟙 _)).mp H
  rw [Category.id_comp] at e
  exact ⟨i, (at_pullback_iff i D u y).mpr e⟩

/-- At most two irreducible components on each actual geometric fibre. -/
def TwoComponents (D : StableMarkedCurveFamily T 0 n) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ T),
    Nat.card (IrreducibleComponent (pullback D.prestable.projection y)) ≤ 2

theorem two_iff (D : StableMarkedCurveFamily T 0 n) (hn : 4 ≤ n) :
    TwoComponents D ↔
    ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ T),
      ∃ i : Fin 4 ↪ Fin n, At i D y := by
  unfold TwoComponents
  refine forall_congr' fun L => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun y => ?_
  let p := D.prestable.projection
  let : GeometricallyConnected p := D.prestable.connected
  let : GeometricallyReduced p := D.prestable.reduced
  let : ConnectedSpace ↥(pullback p y) :=
    GeometricallyConnected.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback _ _)
  let : IsReduced (pullback p y) :=
    GeometricallyReduced.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)
  let s := fibreMarks D.prestable y
  let : Finite (MarkedFamilyIso (pullback.snd p y) (pullback.snd p y) s s) := D.stable L y
  exact (RationalTree.four_iff (s := s) (D.prestable.geometricFibres L y)
    (cartesianMarks_snd p y _ D.prestable.section_eq) hn).symm

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
