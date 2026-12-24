import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckAway
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLoopReference

/-! Deletion sends a two-cusp waist to a primitive element, ruling out every proper power. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (h : 2 < 2 * g + n)
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]
    (B : Lift h C) [Smooth B.source.prestable.projection]
local notation "h₁" => stable_succ h
local notation "C₁" => Lift.source B
local notation "D" => retainedCurve h (C₁)

open WP.V5.Local.ConformalWitness.CuspPuncturedDisk Developing
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
local notation "P" => actualWPPeripheral g (n + 1) h₁
local notation "β" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
local notation "SL₂" => SL(2, ℝ)
open Leading.Fixed.Trinion.Walk
local notation "S" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))

include e in
theorem pair_primitive (t : Fin n) (a b : β)
    (ha : pslConjugateOrInverse ((P).generator 0) a)
    (hb : pslConjugateOrInverse ((P).generator t.succ) b) :
    InteriorWord (S) (b * a) ∧ ∀ d : β, ∀ k : ℕ, 2 ≤ k → d ^ k ≠ b * a := by
  obtain ⟨τ,f⟩ := uniformizes h C
  obtain ⟨H,hH,he⟩ := forget_lift h B e f
  have hh := Deletion.no_power h B e f H hH.continuous he 0 t.succ
    (Fin.succ_ne_zero t).symm a b ha hb
  constructor
  · constructor
    · exact fun h' => hh 0 1 0 (by simpa using h')
    rintro i ⟨u,hu|hu⟩
    · exact hh i u 1 (by simpa using hu)
    exact hh i u (-1) (by simpa using hu)
  intro d k hk hd
  obtain ⟨p,hp,_,hv⟩ := Deletion.waist h B e f H hH.continuous he t a b ha hb
  obtain ⟨c,hc⟩ := Deletion.deck_action h B e f H hH.continuous he d
  have hpow (k : ℕ) (z : ℍ) : H (ρ.val.hom (d ^ k) • z) = (c ^ k : Δ τ) • H z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',map_mul,mul_smul,mul_smul,hc,ih]
      rfl
  apply hp.2.2 c k hk
  apply IsCancelSMul.right_cancel (c ^ k) p (H UpperHalfPlane.I)
  rw [← hpow,hd]
  exact hv _


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
