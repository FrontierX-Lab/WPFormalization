import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGeometricPsiSymmetry

/-! Integration of exterior products of actual closed classes over the ordered boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open ComplexEtale ComplexEtale.Pieces
open StableReal.Joint WP.Geometry.Cohomology

variable {g h m n : ℕ} (r : 2 < 2 * g + (m + 1)) (s : 2 < 2 * h + (n + 1))
    {N M : ℕ} (U : (domains r).FiniteCover N) (V : (domains s).FiniteCover M)

open scoped DirectSum

abbrev TopForms (r : 2 < 2 * g + (m + 1)) :=
  (charts r).C.closedForms (2 * WP.dimension g (m + 1))

def top (x : Carrier r) : Top r :=
  DirectSum.component ℝ ℕ (charts r).C.evenClass (WP.dimension g (m + 1)) x

def representative (x : Carrier r) : TopForms r :=
  (((charts r).C.exactForms (2 * WP.dimension g (m + 1))).mkQ_surjective (top r x)).choose

theorem class_rep (x : Carrier r) :
    ((charts r).C.exactForms (2 * WP.dimension g (m + 1))).mkQ (representative r x) = top r x :=
  (((charts r).C.exactForms (2 * WP.dimension g (m + 1))).mkQ_surjective (top r x)).choose_spec

def pairing (x : Carrier r) (y : Carrier s) : ℝ :=
  integral U V (comparisons r) (comparisons s) (representative r x) (representative s y)

set_option maxHeartbeats 1200000 in
-- Identify the quotient objects for the atlas and its real diagram.
theorem integrate_forms (α : TopForms r) (β : TopForms s) :
    integral U V (comparisons r) (comparisons s) α β =
      actualPair r (((charts r).C.exactForms (2 * WP.dimension g (m + 1))).mkQ α) *
      actualPair s (((charts s).C.exactForms (2 * WP.dimension h (n + 1))).mkQ β) := by
  conv_rhs => rw [actual_pair_independent r U,actual_pair_independent s V]
  exact factor U V (comparisons r) (comparisons s) α β

theorem pairing_eq (x : Carrier r) (y : Carrier s) :
    pairing r s U V x y = actualIntegral r x * actualIntegral s y := by
  rw [pairing,integrate_forms,class_rep,class_rep]
  rfl

theorem independent {N' M' : ℕ} (U' : (domains r).FiniteCover N') (V' : (domains s).FiniteCover M')
    (x : Carrier r) (y : Carrier s) : pairing r s U V x y = pairing r s U' V' x y := by
  rw [pairing_eq,pairing_eq]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
