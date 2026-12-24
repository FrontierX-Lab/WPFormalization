import Papers.WP.Proof.AlgebraicGeometry.ActualIrreducibleUnmarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSmoothApproximation

/-! Unmarked tests of compactness need only smooth curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter ComplexEtale.Ultra
local notation:max "pt " R:max => Spec (CommRingCat.of R)



open SepTree.Attach

/-- Only unmarked smooth generic curves enter this assertion. -/
def SmoothUnmarked (g : ℕ) (V L : Type) [CommRing V] [Field L] [Algebra V L] : Prop :=
  ∀ F : StableMarkedCurveFamily (pt L) g 0, Smooth F.prestable.projection → ModelExists V F

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    [Field L] [Algebra V L] [IsFractionRing V L] [IsAlgClosed L]

include hr in
theorem extend_smooth (h : 2 ≤ g → SmoothUnmarked g V L)
    (F : StableMarkedCurveFamily (pt L) g n)
    [IrreducibleSpace ↥F.prestable.curve] (hs : Smooth F.prestable.projection) :
    ModelExists V F := by
  by_cases hg : 2 ≤ g
  · let i : Fin 0 ↪ Fin n := Fin.castLEEmb (Nat.zero_le n)
    let v := Spec.algebraMap V L ≫ Spec.algebraMap ℂ V
    have hi := forget_all_stable v F hg (geometrically_irreducible F) i
    exact OpenExpansion.extend_selection (by omega) F i hi
      (h hg (actualStableSelectedMarks i F hi) hs)
  exact OpenExpansion.of_irreducible hr F fun e => (hg e).elim

variable {I : Type} (l : Ultrafilter I)
local notation "O" => (Ultra.finite l : Type)
local notation "M" => FieldOf l

theorem smooth_sample (i : Charts hr) (a : I → Rational (families hr i).ground)
    (U : (families hr i).base.Opens) [CompactSpace U.toScheme]
    (ha : ∀ x, (a x).val (IsLocalRing.closedPoint ℂ) ∈ U)
    (hs : Smooth (cartesianStableFamily (families hr i).family U.ι).prestable.projection)
    (h : 2 ≤ g → SmoothUnmarked g O M) :
    ModelExists O (cartesianStableFamily (families hr i).family
      (generic l (families hr i).ground a)) := by
  let B := (families hr i).family
  let p := B.prestable.projection
  let x := generic l (families hr i).ground a
  let _ : IrreducibleSpace ↥(cartesianStableFamily B x).prestable.curve :=
    generic_irreducible l (families hr i).ground B a U ha hs
  apply extend_smooth hr h (cartesianStableFamily B x)
  change Smooth (pullback.snd p x)
  obtain ⟨w, hw⟩ := generic_lift l (families hr i).ground a U ha
  change w ≫ U.ι = x at hw
  rw [← hw]
  let e := iteratedPullbackIso p U.ι w
  let _ : Smooth (pullback.snd p U.ι) := hs
  have H : Smooth (e.inv ≫ pullback.snd (pullback.snd p U.ι) w) := inferInstance
  rw [← iteratedPullbackIso_snd p U.ι w, e.inv_hom_id_assoc] at H
  exact H

end WP.AlgebraicGeometry.MarkedCurves.StableReal
