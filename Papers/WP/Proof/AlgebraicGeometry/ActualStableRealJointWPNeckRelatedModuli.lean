import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRelativeTurn

/-! Joint transfer on every compact set identifies the retained moduli limits. -/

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

theorem transfers_mono {u v : Raw} {p : γ ≃* γ} {K N : Set ℍ}
    (ht : Transfers h u v p K) (hk : N ⊆ K) : Transfers h u v p N := by
  obtain ⟨r, F, hr, hs, hv⟩ := ht
  exact ⟨r, F, hr, hk.trans hs, hv⟩

include hu hv in
theorem related_moduli (t : Fin n)
    (hf : ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in L, Related h (u j) (v j) K) :
    toModuli τ = toModuli υ := by
  classical
  let E := (atTop : Filter ℝ).curry L
  have : E.NeBot := by
    refine ⟨fun hE => ?_⟩
    have he : ∀ᶠ _ in E, False := by rw [hE]; simp
    unfold E at he
    simp only [eventually_curry_iff, eventually_const] at he
  let m := Ultrafilter.of E
  have hj : Tendsto Prod.snd (m : Filter (ℝ × I)) L :=
    tendsto_snd.mono_left ((Ultrafilter.of_le E).trans curry_le_prod)
  have hr : Tendsto Prod.fst (m : Filter (ℝ × I)) atTop :=
    tendsto_fst.mono_left ((Ultrafilter.of_le E).trans curry_le_prod)
  let Q (p : ℝ × I) (ψ : γ ≃* γ) :=
    (∀ i, ∃ d : γ, ψ ((P₀).generator i) = d * (P₀).generator i * d⁻¹) ∧
      Transfers h (u p.2) (v p.2) ψ (closedBall o p.1) ∧
      Transfers h (v p.2) (u p.2) ψ.symm (closedBall o p.1)
  let ψ (p : ℝ × I) := Classical.epsilon (Q p)
  have hq : ∀ᶠ p in (m : Filter (ℝ × I)), Q p (ψ p) := by
    apply Eventually.filter_mono (Ultrafilter.of_le E)
    unfold E
    rw [eventually_curry_iff]
    exact Eventually.of_forall fun r => (hf _ (isCompact_closedBall o r)).mono
      fun j hh => Classical.epsilon_spec (p := Q (r,j)) hh
  apply transfer_moduli h m (hu.comp hj) (hv.comp hj) ψ t (hq.mono fun _ he => he.1)
  · intro K hk
    obtain ⟨b, hb⟩ := hk.isBounded.subset_closedBall o
    filter_upwards [hq, hr.eventually (eventually_ge_atTop b)] with p hp ht
    exact transfers_mono h hp.2.1 (hb.trans (closedBall_subset_closedBall ht))
  · intro K hk
    obtain ⟨b, hb⟩ := hk.isBounded.subset_closedBall o
    filter_upwards [hq, hr.eventually (eventually_ge_atTop b)] with p hp ht
    exact transfers_mono h hp.2.2 (hb.trans (closedBall_subset_closedBall ht))


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
