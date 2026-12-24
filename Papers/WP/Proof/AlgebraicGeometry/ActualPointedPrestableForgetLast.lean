import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Forget the last original section of the same pointed prestable curve. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ}

/-- Removing the last marking keeps the same original curve and projection. -/
def actualPointedPrestableForgetLast (F : PointedPrestableFamily S g (n + 1)) :
    PointedPrestableFamily S g n where
  curve := F.curve
  projection := F.projection
  proper := F.proper
  flat := F.flat
  lfp := F.lfp
  connected := F.connected
  reduced := F.reduced
  geometricFibres := F.geometricFibres
  marks i := F.marks i.castSucc
  section_eq i := F.section_eq i.castSucc
  disjoint := fun _ _ h => F.disjoint (fun he => h (Fin.castSucc_injective _ he))
  smoothMarks i := F.smoothMarks i.castSucc

/-- The original ordered sections commute literally with forgetting and Cartesian pullback. -/
theorem actualPointedPrestableForgetLast_fibreMarks (F : PointedPrestableFamily S g (n + 1))
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) (i : Fin n) :
    fibreMarks (actualPointedPrestableForgetLast F) y i = fibreMarks F y i.castSucc := rfl

end WP.AlgebraicGeometry.MarkedCurves
