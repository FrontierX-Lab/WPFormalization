import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckExpanding

/-! Moving each developing centre into its Dirichlet cell changes only the common conjugator. -/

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

theorem centre_expansion (hf : Expanding h l u v ψ F) :
    ∃ (G : I → ℍ → ℍ) (p : I → γ ≃* γ), Expanding h l u v p G ∧
      (∀ j, G j o ∈ dirichletCell (Δ(v j)) o) ∧
      ∀ j, ∃ d : γ, ∀ a : γ, p j a = d * ψ j a * d⁻¹ := by
  have hj (j : I) : ∃ d : γ, (v j).val.hom d • F j o ∈ dirichletCell (Δ(v j)) o := by
    obtain ⟨w, hw, he⟩ := projection_dirichletCell_surjective (Δ(v j)) o
      (OrbitSurface.projection _ (F j o))
    obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff _ _ _).mp he.symm
    obtain ⟨a, rfl⟩ := (lift (v j)).surjective b
    refine ⟨a, ?_⟩
    rw [← lift_smul]
    exact hb.symm ▸ hw
  choose d hd using hj
  let G := fun (j : I) (z : ℍ) => (v j).val.hom (d j) • F j z
  let p := fun j => (ψ j).trans (MulAut.conj (d j))
  refine ⟨G, p, fun K hk => ?_, hd, fun j => ⟨d j, fun _ => rfl⟩⟩
  filter_upwards [hf K hk] with j hK
  refine ⟨fun z hz => ?_, fun a z hz hw => ?_⟩
  · let A := (lift (v j) (d j) : SL₂)
    have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => A • z) :=
      UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp)
    simpa only [Function.comp_def, G, A, lift_smul] using
      (hc (F j z)).comp z (hK.1 z hz)
  · change _ = (v j).val.hom (d j * ψ j a * (d j)⁻¹) • _
    simp only [G, hK.2 a z hz hw, map_mul, map_inv, mul_smul, inv_smul_smul]

include hu hv in
theorem centre_compact (t : Fin n) (hf : Expanding h l u v ψ F)
    (hc : ∀ j, F j o ∈ dirichletCell (Δ(v j)) o) :
    ∃ x, Tendsto (fun j => F j o) L (𝓝 x) := by
  obtain ⟨a, ha⟩ := second_word h τ t
  obtain ⟨b, hb⟩ := expanding_movers h l hu ψ F hf ((P₀).generator t)
  obtain ⟨c, hd⟩ := expanding_movers h l hu ψ F hf a
  refine bounded_cell h l hv _ (Eventually.of_forall hc) (max b c) ?_
  filter_upwards [hb, hd] with j hj hk
  refine ⟨_, _, ?_, hj.trans (le_max_left _ _), hk.trans (le_max_right _ _)⟩
  intro he
  apply ha
  apply (ψ j).injective
  rw [map_mul, map_mul]
  exact he


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
