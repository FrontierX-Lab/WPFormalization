import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricallyIrreducibleStrip

/-! Component stability of the five-marked two-conic product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineRigidity
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {K : Type} [Field K]

/-- A whole component on one side must reach the polynomial chart there.
Otherwise the entire line is in the affine node chart. -/
theorem side_hits [IsAlgClosed K] {S : Scheme.{0}} (q : X ⟶ S)
    (y : Spec (CommRingCat.of K) ⟶ S) [IsReduced (pullback q y)]
    (h : PrestableFieldFibre (pullback.snd q y) 0)
    (d : D ⟶ X) [IsOpenImmersion d] (c : X ⟶ Y) [Mono (d ≫ c)]
    (k : V ⟶ Y) [IsOpenImmersion k] [IsAffine V] (w : U ⟶ Y)
    (T : Set X) (hd : ∀ x, x ∈ Set.range d ∨ x ∈ T)
    (hk : ∀ x, x ∈ T ∨ c x ∈ Set.range w ∨ c x ∈ Set.range k)
    (Z : IrreducibleComponent (pullback q y))
    (hz : ∀ x ∈ Z.val, x ∉ (pullback.fst q y) ⁻¹' T) :
    (Z.val ∩ ((pullback.fst q y) ⁻¹' Set.range d ∩
      (pullback.fst q y ≫ c) ⁻¹' Set.range w)).Nonempty := by
  obtain ⟨j, hj, he, hr⟩ := actualGenusZero_closedComponent_exists_line _ h Z.val Z.property
  have h₁ (x : ↥(pullback q y)) (hx : x ∈ Z.val) :=
    (hd (pullback.fst q y x)).resolve_right (hz x hx)
  by_contra hn
  apply line_not_in_chart q y j he d c k
  · rintro _ ⟨t, rfl⟩
    exact h₁ (j t) (hr ▸ Set.mem_range_self t)
  rintro _ ⟨t, rfl⟩
  have ht : j t ∈ Z.val := hr ▸ Set.mem_range_self t
  exact ((hk _).resolve_left (hz (j t) ht)).resolve_left fun hw =>
    hn ⟨j t, ht, h₁ (j t) ht, hw⟩

theorem fibre_mark_location {S : Scheme.{0}} (F : PointedPrestableFamily S 0 5)
    (y : Spec (CommRingCat.of K) ⟶ S) (z : Spec (CommRingCat.of K)) (i : Fin 5) :
    pullback.fst F.projection y (fibreMarks F y i z) = F.marks i (y z) :=
  congrArg (fun t : Spec (CommRingCat.of K) ⟶ F.curve => t z)
    (show fibreMarks F y i ≫ pullback.fst F.projection y = y ≫ F.marks i from
      pullback.lift_fst _ _ _)

theorem fibre_mark_injective {S : Scheme.{0}} (F : PointedPrestableFamily S 0 5)
    (y : Spec (CommRingCat.of K) ⟶ S) (z : Spec (CommRingCat.of K)) :
    Function.Injective (fun i => fibreMarks F y i z) := by
  intro i j hij
  by_contra h
  have e := congrArg (pullback.fst F.projection y) hij
  change pullback.fst F.projection y (fibreMarks F y i z) =
    pullback.fst F.projection y (fibreMarks F y j z) at e
  rw [fibre_mark_location, fibre_mark_location] at e
  exact Set.disjoint_left.mp (F.disjoint h) ⟨_, rfl⟩ ⟨_, e.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
