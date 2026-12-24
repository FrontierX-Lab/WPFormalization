import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShortLocal

/-! The inverse contraction away from a collision gives a genuine biholomorphism. -/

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
local notation "D" => retainedCurve h (C₁)

def restorePoint (x : Surface h C) : Surface h₁ B.source :=
  let _ := smooth_contract_iso h B
  ⟨x.point ≫ inv B.contract, by rw [Category.assoc,← B.over_base,IsIso.inv_hom_id_assoc,x.ground]⟩

omit [Smooth C.prestable.projection] in
theorem restore_forget (x : Surface h₁ B.source) :
    restorePoint h B (forgetPoint h B x) = x := by
  let _ := smooth_contract_iso h B
  apply Surface.ext
  change (x.point ≫ B.contract) ≫ inv B.contract = x.point
  rw [Category.assoc,IsIso.hom_inv_id,Category.comp_id]

omit [Smooth C.prestable.projection] in
theorem forget_restore (x : Surface h C) :
    forgetPoint h B (restorePoint h B x) = x := by
  let _ := smooth_contract_iso h B
  apply Surface.ext
  change (x.point ≫ inv B.contract) ≫ B.contract = x.point
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

theorem restore_holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (restorePoint h B) := by
  let _ := smooth_contract_iso h B
  let a : C ⟶ (D) := {
    iso := (asIso B.contract).symm
    hom_over := by
      change inv B.contract ≫ B.source.prestable.projection = _
      rw [← B.over_base,IsIso.inv_hom_id_assoc]
    marks := fun i => by
      change C.prestable.marks i ≫ inv B.contract = _
      rw [← B.marks i,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
      rfl
  }
  let f : Surface h (D) → Surface h₁ B.source := fun x => ⟨x.point, x.ground⟩
  suffices hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f from hf.comp (transport_holomorphic h a)
  intro x
  obtain ⟨A, hd⟩ := covered h (D) x
  let e := diskChart h (D) A
  let u := diskChart h₁ B.source A
  have h₁' : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h (D)) :=
    subset_maximalAtlas (in_atlas h (D) A)
  have h₂ : u ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₁ B.source) :=
    subset_maximalAtlas (in_atlas h₁ B.source A)
  have h₃ : x ∈ e.source := hd
  have h₄ : e x ∈ u.target := e.map_source h₃
  apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ h₄).comp x
    (contMDiffAt_of_mem_maximalAtlas h₁' h₃)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem h₃] with y hy
  apply Surface.ext
  have hz : e y ∈ ball (0 : ℂ) A.r := e.map_source hy
  exact (congrArg Surface.point (e.left_inv hy)).symm.trans
    ((param_point (C := D) h A hz).trans (param_point (C := B.source) h₁ A hz).symm)

def omittedMark : Surface h C := forgetPoint h B (marked h₁ 0)

omit [Smooth C.prestable.projection] in
theorem restore_unmarked {x : Surface h C} (hx : ∀ i, x ≠ marked h i)
    (ho : x ≠ omittedMark h B) (j : Fin (n + 1)) : restorePoint h B x ≠ marked h₁ j := by
  intro he
  have hz := congrArg (forgetPoint h B) he
  rw [forget_restore] at hz
  cases j using Fin.cases with
  | zero => exact ho hz
  | succ i => exact hx i (hz.trans (Surface.ext (B.marks i)))


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
