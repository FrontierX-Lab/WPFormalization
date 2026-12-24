import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkedHomeomorph

/-! A single labelled change of marking on both the filled surfaces and the universal covers. -/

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

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]
    (B : Lift h C) [Smooth B.source.prestable.projection]
local notation "C₁" => Lift.source B

variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
  {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
  (e : UniformizedBy (stable_succ h) B.source ρ) (f : UniformizedBy h C τ)

open Physical Physical.Surgery
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "X₀" => BorderedWP.MarkedClass P₁ 0


variable {C' : StableMarkedCurveFamily k₀ g n} [Smooth C'.prestable.projection]
    (L : Lift h C') [Smooth L.source.prestable.projection]
    {σ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0}
    (v : UniformizedBy (stable_succ h) L.source σ)


variable {υ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (u : UniformizedBy h C' υ)

theorem markings :
    ∃ (R : ℍ ≃ₜ ℍ) (J : Surface h C ≃ₜ Surface h C'),
      (∀ (a : γ) z, R (τ.val.hom a • z) = υ.val.hom a • R z) ∧
      (∀ z, J (oldChart h f z) = oldChart h u (R z)) ∧
      ∀ i, J (marked h i) = marked h i := by
  obtain ⟨F, A, ha, hp, hm⟩ := marked_homeomorph τ
  obtain ⟨G, D, hd, hq, hn⟩ := marked_homeomorph υ
  let J := (f.choose.toHomeomorph.trans A.symm).trans (D.trans u.choose.symm.toHomeomorph)
  refine ⟨F.symm.trans G, J, ?_, ?_, ?_⟩
  · intro a z
    obtain ⟨w, rfl⟩ := F.surjective z
    change G (F.symm (τ.val.hom a • F w)) = υ.val.hom a • G (F.symm (F w))
    rw [← ha, F.symm_apply_apply, F.symm_apply_apply, hd]
  · intro z
    obtain ⟨w, rfl⟩ := F.surjective z
    change u.choose.symm (D (A.symm (f.choose (f.choose.symm _)))) =
      u.choose.symm ((op υ) (G (F.symm (F w))))
    rw [f.choose.apply_symm_apply, F.symm_apply_apply]
    simp only [Function.comp_apply, ← hp, A.symm_apply_apply, hq]
  · intro i
    change u.choose.symm (D (A.symm (f.choose (marked h i)))) = _
    rw [f.choose_spec, ← hm, A.symm_apply_apply, hn, ← u.choose_spec, u.choose.symm_apply_apply]

theorem filled_markings :
    ∃ (R : ℍ ≃ₜ ℍ) (J : Surface h C ≃ₜ Surface h C'),
      (∀ (a : β) z, R (ρ.val.hom a • z) = σ.val.hom a • R z) ∧
      (∀ z, J (forgetPoint h B (oldChart h₁ e z)) = forgetPoint h L (oldChart h₁ v (R z))) ∧
      ∀ i, J (marked h i) = marked h i := by
  obtain ⟨R, A, ha, hp, hm⟩ := markings h₁ e v
  let K (Y : StableMarkedCurveFamily k₀ g n) [Smooth Y.prestable.projection]
      (N : Lift h Y) [Smooth N.source.prestable.projection] :
      Surface h₁ N.source ≃ₜ Surface h Y :=
    ⟨⟨forgetPoint h N, restorePoint h N, restore_forget h N, forget_restore h N⟩,
      (forget_holomorphic h N).continuous, (restore_holomorphic h N).continuous⟩
  let J := (K C B).symm.trans (A.trans (K C' L))
  refine ⟨R, J, ha, fun z => ?_, fun i => ?_⟩
  · change forgetPoint h L (A (restorePoint h B (forgetPoint h B _))) = _
    rw [restore_forget, hp]
  · have hb : forgetPoint h B (marked h₁ i.succ) = marked h i := Surface.ext (B.marks i)
    rw [← hb]
    change forgetPoint h L (A (restorePoint h B (forgetPoint h B _))) = _
    rw [restore_forget, hm]
    exact Surface.ext (L.marks i)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
