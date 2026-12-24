import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckForget

/-! Lift the literal forgetful contraction to the two uniformizing half-planes. -/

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
  {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ) (f : UniformizedBy h C τ)

theorem forget_lift :
    ∃ H : ℍ → ℍ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ H ∧ ∀ z,
      (f.choose.symm ((op τ) (H z))).point =
        (e.choose.symm ((op ρ) z)).point ≫ B.contract := by
  let k := forgetPoint h B
  let p := e.choose.symm ∘ (op ρ)
  let T := f.choose ∘ k ∘ p
  have hT : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ T := by
    have a : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (op ρ) :=
      ((oldPoint_analytic (Δ ρ)).comp (OrbitSurface.analytic_projection (Δ ρ))).of_le (by simp)
    have b : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ p := (e.choose.symm.contMDiff.of_le (by simp)).comp a
    exact (f.choose.contMDiff.of_le (by simp)).comp ((forget_holomorphic h B).comp b)
  have ho (z : ℍ) : T z ∈ range (oldPoint (Δ τ)) := by
    apply (ordinary_iff τ).mpr
    intro t ht
    let _ := smooth_contract_iso h B
    have he : k (p z) = marked h t := f.choose.injective (ht.trans (f.choose_spec t).symm)
    have h₀ : p z = marked h₁ t.succ := by
      apply Surface.ext
      apply (cancel_mono B.contract).mp
      exact (congrArg Surface.point he).trans (B.marks t).symm
    have hz : e.choose (p z) = (op ρ) z := e.choose.apply_symm_apply _
    exact Sum.inl_ne_inr (hz.symm.trans ((congrArg e.choose h₀).trans (e.choose_spec t.succ)))
  obtain ⟨w,hw⟩ := ho UpperHalfPlane.I
  obtain ⟨v,rfl⟩ := OrbitSurface.projection_surjective (Δ τ) w
  obtain ⟨H,_,hh,hH⟩ := annulus_lift (Δ τ) T hT ho UpperHalfPlane.I v hw.symm
  refine ⟨H,hH,fun z => ?_⟩
  have hz : f.choose.symm ((op τ) (H z)) = k (p z) :=
    (congrArg f.choose.symm (hh z).symm).trans (f.choose.symm_apply_apply _)
  exact congrArg Surface.point hz


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
