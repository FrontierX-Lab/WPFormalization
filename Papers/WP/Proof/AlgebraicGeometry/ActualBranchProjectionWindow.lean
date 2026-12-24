import Papers.WP.Proof.AlgebraicGeometry.ActualBranchPrincipalNormalization

/-! Open coordinate windows on the branch target, preserving the original base map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {T : Scheme.{0}}
    {p : T ⟶ Spec (CommRingCat.of R)} {x : T}

structure Window (p : T ⟶ Spec (CommRingCat.of R)) (x : T)
    (A : Type) [CommRing A] [Algebra R A] where
  src : Scheme.{0}
  inc : src ⟶ T
  coord : src ⟶ Spec (CommRingCat.of A)
  inc_open : IsOpenImmersion inc
  coord_open : IsOpenImmersion coord
  point : src
  atPoint : inc point = x
  base : inc ≫ p = coord ≫ Spec.algebraMap R A

attribute [instance] Window.inc_open Window.coord_open

namespace Window

variable (W : Window p x A)

abbrev centre : Spec (CommRingCat.of A) := W.coord W.point

theorem centre_base : Spec.algebraMap R A W.centre = p x := by
  rw [centre, ← Scheme.Hom.comp_apply, ← W.base, Scheme.Hom.comp_apply, W.atPoint]

theorem refine_open (U : T.Opens) (hu : x ∈ U) :
    ∃ V : Window p x A, V.centre = W.centre ∧ Set.range V.inc ⊆ U := by
  let Q := W.inc ⁻¹ᵁ U
  let z : Q := ⟨W.point, by change W.inc W.point ∈ U; rwa [W.atPoint]⟩
  let V : Window p x A := {
    src := Q
    inc := Q.ι ≫ W.inc
    coord := Q.ι ≫ W.coord
    inc_open := inferInstance
    coord_open := inferInstance
    point := z
    atPoint := W.atPoint
    base := by rw [Category.assoc, W.base, Category.assoc] }
  refine ⟨V, rfl, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact t.property

end Window

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
