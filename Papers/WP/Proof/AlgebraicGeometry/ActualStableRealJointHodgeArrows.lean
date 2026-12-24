import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSpan
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSite

/-! The genuine affine comparison supplies both flat legs and their dual transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u

open WP.Geometry.Prestable

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {A B L : CommRingCat.{0}} {q : Spec A ⟶ ground} {p : Spec B ⟶ ground}
    {G : StableMarkedCurveFamily (Spec A) 4 0} {F : StableMarkedCurveFamily (Spec B) 4 0}

namespace AffineComparison

variable (D : AffineComparison q p G F L)

def fromLeft (s : Primal 4 G.prestable.projection) : Leg D.projection :=
  ⟨⟨A,G,s⟩,D.leftAlg,D.leftFlat,D.toLeft,D.leftCart⟩

def fromRight (t : Primal 4 F.prestable.projection) : Leg D.projection :=
  ⟨⟨B,F,t⟩,D.rightAlg,D.rightFlat,D.toRight,D.rightCart⟩

variable (s : Primal 4 G.prestable.projection) (t : Primal 4 F.prestable.projection)

def compare : Matrix (Fin 4) (Fin 4) L :=
  (D.fromLeft s).matrix (D.fromRight t)

theorem inverse :
    D.compare s t * (D.fromRight t).matrix (D.fromLeft s) = 1 ∧
    (D.fromRight t).matrix (D.fromLeft s) * D.compare s t = 1 :=
  ⟨transition_inverse _ _, transition_inverse _ _⟩

theorem triple (c : Leg D.projection) :
    D.compare s t * (D.fromRight t).matrix c = (D.fromLeft s).matrix c :=
  transition_triple _ _ _

instance proper : IsProper D.projection := by
  let _ := G.prestable.proper
  exact MorphismProperty.of_isPullback D.span.leftCart inferInstance

instance compact : CompactSpace ↥(D.span.curve) :=
  QuasiCompact.compactSpace_of_compactSpace D.projection

instance separated : D.span.curve.IsSeparated :=
  ⟨by rw [← terminal.comp_from D.projection]; infer_instance⟩

variable {M : Type} [CommRing M] [Algebra L M] [Module.Flat L M] {Z : Scheme.{0}}
    {r : Z ⟶ Spec (CommRingCat.of M)} {f : Z ⟶ D.span.curve}
    (H : IsPullback f r D.projection (Spec.algebraMap L M))

theorem refine_triple (c : Leg r) :
    (D.compare s t).map (algebraMap L M) * ((D.fromRight t).restrict H).matrix c =
      ((D.fromLeft s).restrict H).matrix c := by
  rw [compare, ← Leg.matrix_restrict H]
  exact transition_triple _ _ _

end AffineComparison

end WP.AlgebraicGeometry.MarkedCurves.Hodge
