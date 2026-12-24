import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckStableWords

/-! On expanding disks every fixed transfer word moves the centre a bounded distance. -/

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

open WP.Geometry.HyperbolicDirichlet Axial Axial.Classification Axial.AxisClassification
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
variable {Γ Λ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
local notation "o" => UpperHalfPlane.I

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)

variable {I : Type} (l : Ultrafilter I) {u : I →
    BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (hu : Tendsto u (l : Filter I) (𝓝 τ))
local notation "L" => (l : Filter I)

variable {v : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    {υ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (hv : Tendsto v (l : Filter I) (𝓝 υ))
    (ψ : I → Deck (actualWPReference g n h).val ≃* Deck (actualWPReference g n h).val)
    (F : I → ℍ → ℍ)

def Expanding (u v : I → Raw) (ψ : I → γ ≃* γ) (F : I → ℍ → ℍ) : Prop :=
  ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in L,
    (∀ z ∈ K, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (F j) z) ∧
    ∀ a : γ, ∀ z ∈ K, (u j).val.hom a • z ∈ K →
      F j ((u j).val.hom a • z) = (v j).val.hom (ψ j a) • F j z

theorem expanding_bound {w : I → ℍ} {x : ℍ} (hw : Tendsto w L (𝓝 x))
    (hf : ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in L, ∀ z ∈ K, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (F j) z) :
    ∃ b : ℝ, ∀ᶠ j in L, dist (F j o) (F j (w j)) ≤ b := by
  obtain ⟨r, hr, hk⟩ := readSet_exhausts ((isCompact_closedBall x 1).insert o)
  obtain ⟨K, hK, hs⟩ := readSet_compact hr
  have ho := hk (mem_insert o _)
  have hx := hk (mem_insert_of_mem _ (mem_closedBall_self (by norm_num)))
  let b := dist (radialHalf r⁻¹ o) (radialHalf r⁻¹ x)
  have hh : Tendsto (fun j => dist (radialHalf r⁻¹ o) (radialHalf r⁻¹ (w j))) L (𝓝 b) :=
    tendsto_const_nhds.dist ((radialHalf_inverse hr hx).1.continuousAt.tendsto.comp hw)
  refine ⟨b + 1, ?_⟩
  filter_upwards [hf K hK, hw.eventually (closedBall_mem_nhds x (by norm_num : (0:ℝ) < 1)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with j hj hm hb
  have he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (F j ∘ radialHalf r) := by
    intro z
    exact (hj _ (hs (show radialHalf r z ∈ readSet r by
      rw [← radialHalf_range hr]; exact mem_range_self z))).comp z
      (radialHalf_smooth ((radialHalf_inside hr z).trans hr.2))
  have hle := schwarz_pick he (radialHalf r⁻¹ o) (radialHalf r⁻¹ (w j))
  rw [Function.comp_apply, Function.comp_apply, (radialHalf_inverse hr ho).2,
    (radialHalf_inverse hr (hk (mem_insert_of_mem _ hm))).2] at hle
  exact hle.trans hb.le

include hu in
theorem expanding_movers (hf : Expanding h l u v ψ F) (a : γ) :
    ∃ b : ℝ, ∀ᶠ j in L, dist (F j o) ((v j).val.hom (ψ j a) • F j o) ≤ b := by
  let w := τ.val.hom a • o
  have hw : Tendsto (fun j => (u j).val.hom a • o) L (𝓝 w) :=
    ((((continuous_representation_evaluation _ a).comp continuous_subtype_val).tendsto τ).comp
      hu).smul tendsto_const_nhds
  obtain ⟨b, hb⟩ := expanding_bound l F hw (fun K hk => (hf K hk).mono fun _ p => p.1)
  refine ⟨b, ?_⟩
  filter_upwards [hb, hf _ ((isCompact_closedBall w 1).insert o),
    hw.eventually (closedBall_mem_nhds w (by norm_num : (0:ℝ) < 1))] with j hj hk hm
  rw [← hk.2 a o (mem_insert _ _) (mem_insert_of_mem _ hm)]
  exact hj


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
