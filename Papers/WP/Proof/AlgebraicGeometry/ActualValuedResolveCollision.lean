import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCollisionStable

/-! Adding one colliding mark by a rational tail modification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree


/-- Resolve a collision with a smooth marking. The contraction is an isomorphism
on the generic fibre, and carries each lifted section to the prescribed one. -/
theorem resolve_collision {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Algebra ℂ V] [Field K] [Algebra V K] [IsFractionRing V K] {g n : ℕ}
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n) (i : Fin n)
    (a : Spec (CommRingCat.of V) ⟶ E.prestable.curve)
    (ha : a ≫ E.prestable.projection = 𝟙 _)
    (hne : Spec.algebraMap V K ≫ a ≠ Spec.algebraMap V K ≫ E.prestable.marks i)
    (he : a (IsLocalRing.closedPoint V) = E.prestable.marks i (IsLocalRing.closedPoint V)) :
    ∃ (F : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g (n + 1))
      (f : F.prestable.curve ⟶ E.prestable.curve)
      (hf : f ≫ E.prestable.projection = F.prestable.projection),
      (∀ j : Fin n, F.prestable.marks j.castSucc ≫ f = E.prestable.marks j) ∧
      F.prestable.marks (Fin.last n) ≫ f = a ∧
      IsIso (Cutting.fibreMap (Spec.algebraMap V K) f hf) := by
  have := E.prestable.proper
  obtain ⟨L⟩ := Collision.make E i a ha (fun h => hne (congrArg (Spec.algebraMap V K ≫ ·) h)) he
  refine ⟨L.family he,L.D.down,rfl,L.old,L.last,?_⟩
  have hd : algebraMap V K L.d ≠ 0 :=
    fun h => L.nonzero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
  exact L.F.unchanged_fibre L.d (algebraMap V K) L.D hd

end WP.AlgebraicGeometry.MarkedCurves.SepTree
