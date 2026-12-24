import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickOne
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMarkedArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCuspLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusPick

/-! The forgetful contraction is holomorphic across the forgotten marked point on a smooth fibre. -/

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

omit [Smooth C.prestable.projection] in
theorem smooth_contract_iso : IsIso B.contract := by
  let _ : IsIso B.c := Tail.keep_iso B.A h (Tail.drop h B.A) B.x inferInstance
  unfold Lift.contract
  infer_instance

def forgetPoint (x : Surface h₁ B.source) : Surface h C :=
  ⟨x.point ≫ B.contract, by rw [Category.assoc, B.over_base, x.ground]⟩

theorem forget_holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (forgetPoint h B) := by
  let _ := smooth_contract_iso h B
  let a : (D) ⟶ C := { iso := asIso B.contract, hom_over := B.over_base, marks := B.marks }
  let f : Surface h₁ B.source → Surface h (D) := fun x => ⟨x.point, x.ground⟩
  suffices hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f from (transport_holomorphic h a).comp hf
  intro x
  obtain ⟨A, hd⟩ := covered h₁ B.source x
  let e := diskChart h₁ B.source A
  let u := diskChart h (D) A
  have h₁' : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h₁ B.source) :=
    subset_maximalAtlas (in_atlas h₁ B.source A)
  have h₂ : u ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h (D)) := subset_maximalAtlas (in_atlas h (D) A)
  have h₃ : x ∈ e.source := hd
  have h₄ : e x ∈ u.target := e.map_source h₃
  apply ((contMDiffAt_symm_of_mem_maximalAtlas h₂ h₄).comp x
    (contMDiffAt_of_mem_maximalAtlas h₁' h₃)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem h₃] with y hy
  apply Surface.ext
  have hz : e y ∈ ball (0 : ℂ) A.r := e.map_source hy
  exact (congrArg Surface.point (e.left_inv hy)).symm.trans
    ((param_point (C := B.source) h₁ A hz).trans (param_point (C := D) h A hz).symm)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
