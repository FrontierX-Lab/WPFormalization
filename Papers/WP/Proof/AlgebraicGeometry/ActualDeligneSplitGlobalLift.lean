import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitAllValues
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitSingleLift

/-! Exact interpolation on split zero divisors of stable curves via
native vanishing on the original curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1

variable [IsAlgClosed K] [IsReduced X] {Y : Scheme.{0}} [Finite ↥Y]
    (f : Y ⟶ X) [LocallyOfFiniteType (f ≫ q)] (hO : iSup O = ⊤)
    (L : X.Modules)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    {g d e : ℕ} (P : PrestableFieldFibre q g)

local notation "U" => jump O L F
local notation "G" => actualZariskiLinePowerSections O U

variable (t : actualZariskiLinePowerSections O (jump O L F) e)
    (h : Equation O (jump O L F) f t)
    (ha : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (jump O L F) t))
    (hc : ∀ Z (hZ : Z ∈ irreducibleComponents X),
      hZ.1.genericPoint ∈ actualZariskiLinePowerSections_nonvanishing O (jump O L F) t)
    (hv : Subsingleton (actualNativeAffineModuleCohomology q
      (actualZariskiGluedLine O (fun i j => jump O L F i j ^ d)) 1))

include P h ha hc hv in
theorem lift_all [IsClosedImmersion f] [IsReduced Y] (v : Y → K) :
    ∃ s ∈ actualAffineSectionRing_grade q O U (e + d),
      ∀ y, atPoint q O U f hO y s = v y := by
  have ht : actualFramedLinePower_pullbackOpen O U f e ⊤ t = 0 :=
    Subtype.ext (funext (h.vanishes O U f t))
  have hp := actualNodalFramedLinePower_globalClosedTest_lift_of_nativeH1_zero
    q P L O F f hO t ha hc ht hv
  rw [add_comm e d]
  exact all_values q O U f hO hp (lift_one q O f hO L F P t h ha hc hv) v

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
