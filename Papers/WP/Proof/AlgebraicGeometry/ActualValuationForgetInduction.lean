import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetJoin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointComplexCoarseSpace

/-! Forgetting the first mark over a valuation ring, with any number of remaining marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    (K : Type) [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
    {g n : ℕ}
local notation "η" => Spec.algebraMap V K

theorem step (h : 2 < 2 * g) (A : StableMarkedCurveFamily (pt V) g (n + 1)) :
    Step (η) A := by
  induction n generalizing g with
  | zero => exact one h A
  | succ n ih =>
    let E := cartesianStableFamily
      (complexStableOnePointOfCoefficients ⟨(1,0),Or.inl one_ne_zero⟩) (Spec.algebraMap ℂ V)
    obtain ⟨D,i,j,hi,hj,hm,_,_,hs,hc,_⟩ := SepTree.Attach.stable_join A E
    have hv (t : Fin (n + 1)) : D.prestable.marks t = A.prestable.marks t.castSucc ≫ i := by
      rw [hm]
      exact Fin.addCases_left t
    let _ : Finite (irreducibleComponents ↥(pt V)) := by
      rw [irreducibleComponents_eq_singleton]
      infer_instance
    exact step_of_join (η) A E D i j hi hj hs hc hv (Spec.algebraMap ℂ V)
      (by omega) (ih (by omega) D)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
