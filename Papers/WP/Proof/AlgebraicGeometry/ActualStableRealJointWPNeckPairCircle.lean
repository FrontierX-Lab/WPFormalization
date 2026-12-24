import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairLaw

/-! The normalized circle action on labelled unmarked surfaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0

def pairCircle (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q)
    (t : AddCircle (1 : ℝ)) (z : U₀) : U₀ :=
  (pairTurn_periodic h hs hp (toMarkedClass z.out)).lift t

theorem pairCircle_proj (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q)
    (t : ℝ) (x : X₀) :
    pairCircle h hs hp (t : AddCircle (1 : ℝ)) (forgetMarking (P₀) 0 x) =
      forgetMarking (P₀) 0 (pairTurn h p q t x) := by
  let C := actualBorderedInversePrecompositionAction (P₀) 0 (actualGeometricMarkingGroup (P₀))
  let y := toMarkedClass (forgetMarking (P₀) 0 x).out
  have he : forgetMarking (P₀) 0 y = forgetMarking (P₀) 0 x := Quot.out_eq _
  obtain ⟨b,hb⟩ := (C.orbit_fibres _ _).mp he
  change move (P₀) 0 C b y = x at hb
  rw [pairCircle,Function.Periodic.lift_coe]
  change forgetMarking (P₀) 0 (pairTurn h p q t y) = _
  exact (C.orbit_fibres _ _).mpr ⟨b,(pairTurn_marking h hs hp C b t y).trans
    (congrArg (pairTurn h p q t) hb)⟩

theorem pairCircle_zero (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q)
    (z : U₀) : pairCircle h hs hp 0 z = z := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep z
  exact (pairCircle_proj h hs hp 0 (toMarkedClass r)).trans
    (congrArg (forgetMarking (P₀) 0) (pairTurn_zero h hs hp _))

theorem pairCircle_add (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q)
    (s t : AddCircle (1 : ℝ)) (z : U₀) :
    pairCircle h hs hp (s + t) z = pairCircle h hs hp t (pairCircle h hs hp s z) := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep z
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective t
  have ha := pairCircle_proj h hs hp a (toMarkedClass r)
  have hb := pairCircle_proj h hs hp b (pairTurn h p q a (toMarkedClass r))
  have hc := pairCircle_proj h hs hp (a+b) (toMarkedClass r)
  rw [pairTurn_add h hs hp,← hb,← ha] at hc
  exact hc

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
