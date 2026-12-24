import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortCap

/-! An entire short separating waist maps near its retained puncture after deletion. -/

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


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => stable_succ h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "β" => Deck (Subtype.val R₁)

theorem short_local (C : StableMarkedCurveFamily k₀ g n) [Smooth C.prestable.projection]
    (t : Fin n) (U : Set (Surface h C)) (hu : U ∈ 𝓝 (Surface.marked h t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (B : Lift h C) [Smooth B.source.prestable.projection]
      (r : Raw) (e : UniformizedBy h₁ B.source r) (a b : β),
      pslConjugateOrInverse ((P₁).generator 0) a →
      pslConjugateOrInverse ((P₁).generator t.succ) b →
      ∀ z : ℍ, dist z (r.val.hom (b*a) • z) < ε →
        forgetPoint h B (e.choose.symm ((op r) z)) ∈ U := by
  obtain ⟨s,f⟩ := uniformizes h C
  have hv : f.choose.symm ⁻¹' U ∈ 𝓝 (markedCentre s t) := by
    rw [← f.choose_spec t]
    exact f.choose.symm.continuous.continuousAt (by rwa [f.choose.symm_apply_apply])
  obtain ⟨ε,hε,hc⟩ := cusp_short (Δ s) (Filling.ends s t) _ hv
  refine ⟨ε,hε,fun B _ r e a b ha hb z hz => ?_⟩
  obtain ⟨H,hH,hp⟩ := forget_lift h B e f
  obtain ⟨d,hd,he,hd'⟩ := Deletion.waist h B e f H hH.continuous hp t a b ha hb
  have hs := (schwarz_pick hH _ _).trans_lt hz
  rw [hd'] at hs
  have hv' : f.choose.symm ((op s) (H z)) ∈ U := hc ⟨d,hd⟩ (Sum.inr.inj he) (H z) hs
  have hE : f.choose.symm ((op s) (H z)) = forgetPoint h B (e.choose.symm ((op r) z)) :=
    Surface.ext (hp z)
  rwa [← hE]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
