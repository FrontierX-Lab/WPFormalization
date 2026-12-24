import Papers.WP.Proof.AlgebraicGeometry.ActualRationalMiddleMarkChoice

/-! Stable five-label selections on rational fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineRigidity

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {K : Type} [Field K] {X : Scheme.{0}} {n : ℕ}
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}


variable [IsAlgClosed K] [IsReduced X] [ConnectedSpace ↥X]

theorem five_iff (h : PrestableFieldFibre q 0)
    (hs : ∀ i, s i ≫ q = 𝟙 _) [Finite (MarkedFamilyIso q q s s)] (hn : 5 ≤ n) :
    (∃ i : Fin 5 ↪ Fin n, Finite (MarkedFamilyIso q q (s ∘ i) (s ∘ i))) ↔
      Nat.card (IrreducibleComponent X) ≤ 3 := by
  have hj := actualGenusZero_closedComponent_exists_line q h
  constructor
  · rintro ⟨i, hi⟩
    have ht := actualField_rationalComponentStable_of_closedLineComponents q h (s ∘ i)
      (fun k => hs (i k)) hj
    have hc := (component_bound h ht).1
    omega
  intro hc
  have ht := actualField_rationalComponentStable_of_closedLineComponents q h s hs hj
  let : Finite (IrreducibleComponent X) :=
    (actual_prestable_fibre_finite_componentOverlaps h).1
  have := h.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨i, hi⟩ := choose_stable_subset ht h.nodal hn (by decide) (by omega) (by omega)
  exact ⟨i, finite_of_component_stability h hi (fun k => hs (i k))⟩

end WP.AlgebraicGeometry.MarkedCurves.RationalTree

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

variable {n : ℕ} {T : Scheme.{0}}

/-- At most three irreducible components on each actual geometric fibre. -/
def ThreeComponents (D : StableMarkedCurveFamily T 0 n) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ T),
    Nat.card (IrreducibleComponent (pullback D.prestable.projection y)) ≤ 3

theorem three_iff (D : StableMarkedCurveFamily T 0 n) (hn : 5 ≤ n) :
    ThreeComponents D ↔
    ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ T),
      ∃ i : Fin 5 ↪ Fin n, At i D y := by
  unfold ThreeComponents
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
  exact (RationalTree.five_iff (s := s) (D.prestable.geometricFibres L y)
    (cartesianMarks_snd p y _ D.prestable.section_eq) hn).symm


theorem three_for_five (D : StableMarkedCurveFamily T 0 5) : ThreeComponents D := by
  apply (three_iff _ (by decide)).mpr
  intro L _ _ y
  exact ⟨Function.Embedding.refl _, D.stable L y⟩

theorem three_id (hn : 5 ≤ n) (D : StableMarkedCurveFamily T 0 n) :
    ThreeComponents (cartesianStableFamily D (𝟙 T)) ↔ ThreeComponents D := by
  rw [three_iff _ hn, three_iff _ hn]
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun y => exists_congr fun i => ?_
  rw [at_pullback_iff, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
