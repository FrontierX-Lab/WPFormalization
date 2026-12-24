import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckActiveFrame

/-! The marked group law and the action of the full label preserving group. -/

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

theorem pairTurn_zero (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q) (x : X₀) :
    pairTurn h p q 0 x = x := by
  rcases lt_or_ge (pairMoment p q (forgetMarking (P₀) 0 x)) (turnRadius ^ 2 / 2) with ha|ha
  · obtain ⟨D,i,⟨F⟩,hi,hl⟩ := active_frame h hs hp x ha
    rw [pairTurn_eq h hs F hi x hl,waistTurn_zero]
  exact pairTurn_inactive h hs x ha _

theorem pairTurn_add (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q)
    (t u : ℝ) (x : X₀) :
    pairTurn h p q (t + u) x = pairTurn h p q u (pairTurn h p q t x) := by
  rcases lt_or_ge (pairMoment p q (forgetMarking (P₀) 0 x)) (turnRadius ^ 2 / 2) with ha|ha
  · obtain ⟨D,i,⟨F⟩,hi,hl⟩ := active_frame h hs hp x ha
    rw [pairTurn_eq h hs F hi x hl,waistTurn_add,pairTurn_eq h hs F hi x hl,
      pairTurn_eq h hs F hi _ (by rwa [waistTurn_cuff])]
  simp only [pairTurn_inactive h hs x ha]

theorem pairTurn_moment (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q)
    (t : ℝ) (x : X₀) :
    pairMoment p q (forgetMarking (P₀) 0 (pairTurn h p q t x)) =
      pairMoment p q (forgetMarking (P₀) 0 x) := by
  rcases lt_or_ge (pairMoment p q (forgetMarking (P₀) 0 x)) (turnRadius ^ 2 / 2) with ha|ha
  · obtain ⟨D,i,⟨F⟩,hi,hl⟩ := active_frame h hs hp x ha
    rw [pairTurn_eq h hs F hi x hl,(active_read h hs F hi x hl).1,
      (active_read h hs F hi _ (by rwa [waistTurn_cuff])).1,waistTurn_cuff]
  rw [pairTurn_inactive h hs x ha]

theorem pairTurn_marking (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q)
    {M : GeometricMarkingGroup (P₀)} (C : BorderedWP.InversePrecompositionAction (P₀) 0 M)
    (b : MappingClass (P₀) M) (t : ℝ) (x : X₀) :
    move (P₀) 0 C b (pairTurn h p q t x) = pairTurn h p q t (move (P₀) 0 C b x) := by
  have he : forgetMarking (P₀) 0 x = forgetMarking (P₀) 0 (move (P₀) 0 C b x) :=
    (C.orbit_fibres _ _).mpr ⟨b,rfl⟩
  rcases lt_or_ge (pairMoment p q (forgetMarking (P₀) 0 x)) (turnRadius ^ 2 / 2) with ha|ha
  · obtain ⟨D,i,⟨F⟩,hi,hl⟩ := active_frame h hs hp x ha
    rw [he] at ha
    obtain ⟨E,j,⟨B⟩,hj,hr⟩ := active_frame h hs hp _ ha
    rw [pairTurn_eq h hs F hi x hl,pairTurn_eq h hs B hj _ hr]
    exact based_equivariance h hs x F B hi hj C b hl hr t
  rw [pairTurn_inactive h hs x ha,pairTurn_inactive h hs _ (he ▸ ha)]

theorem pairTurn_periodic (hs : 2 < 2 * g + (n - 2)) {p q : Fin n} (hp : p ≠ q)
    (x : X₀) :
    Function.Periodic (fun t : ℝ => forgetMarking (P₀) 0 (pairTurn h p q t x)) 1 := by
  rcases lt_or_ge (pairMoment p q (forgetMarking (P₀) 0 x)) (turnRadius ^ 2 / 2) with ha|ha
  · obtain ⟨D,i,⟨F⟩,hi,hl⟩ := active_frame h hs hp x ha
    simp_rw [pairTurn_eq h hs F hi x hl]
    exact waistTurn_periodic F i x
  intro t
  simp only [pairTurn_inactive h hs x ha]

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
