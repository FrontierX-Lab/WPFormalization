import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckJointLimits
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedModuli

/-! Select increasing compact disks jointly for both directions of the retained transfer. -/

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

theorem select_expansion (u v : I → Raw)
    (hf : ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in L, Transfers h (u j) (v j) (ψ j) K)
    (m : Ultrafilter (ℝ × I)) (hm : (m : Filter (ℝ × I)) ≤ (atTop : Filter ℝ).curry L) :
    ∃ G, Expanding h m (u ∘ Prod.snd) (v ∘ Prod.snd) (ψ ∘ Prod.snd) G := by
  classical
  let K (p : ℝ × I) := closedBall o p.1
  let P (p : ℝ × I) (G : ℍ → ℍ) :=
    (∀ z ∈ K p, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ G z) ∧
      ∀ a : γ, ∀ z ∈ K p, (u p.2).val.hom a • z ∈ K p →
        G ((u p.2).val.hom a • z) = (v p.2).val.hom (ψ p.2 a) • G z
  let G (p : ℝ × I) := Classical.epsilon (P p)
  have hg : ∀ᶠ p in (m : Filter (ℝ × I)), P p (G p) := by
    apply Eventually.filter_mono hm
    rw [eventually_curry_iff]
    refine Eventually.of_forall fun r => ?_
    filter_upwards [hf _ (isCompact_closedBall o r)] with j hj
    obtain ⟨s, U, _, hk, ha, he⟩ := hj
    exact Classical.epsilon_spec (p := P (r,j))
      ⟨U, fun z hz => ha z (hk hz), fun a z hz hy => he a z (hk hz) (hk hy)⟩
  have hr : Tendsto Prod.fst (m : Filter (ℝ × I)) atTop :=
    tendsto_fst.mono_left (hm.trans curry_le_prod)
  refine ⟨G, fun W hw => ?_⟩
  obtain ⟨b, hb⟩ := hw.isBounded.subset_closedBall o
  filter_upwards [hg, hr.eventually (eventually_ge_atTop b)] with p hp ht
  have hs : W ⊆ K p := hb.trans (closedBall_subset_closedBall ht)
  exact ⟨fun z hz => hp.1 z (hs hz), fun a z hz hy => hp.2 a z (hs hz) (hs hy)⟩

include hu hv in
theorem transfer_moduli (t : Fin n)
    (hp : ∀ᶠ j in L, ∀ i, ∃ d : γ, ψ j ((P₀).generator i) = d * (P₀).generator i * d⁻¹)
    (hf : ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in L, Transfers h (u j) (v j) (ψ j) K)
    (hg : ∀ K : Set ℍ, IsCompact K → ∀ᶠ j in L, Transfers h (v j) (u j) (ψ j).symm K) :
    toModuli τ = toModuli υ := by
  let E := (atTop : Filter ℝ).curry L
  have : E.NeBot := by
    refine ⟨fun hE => ?_⟩
    have he : ∀ᶠ _ in E, False := by rw [hE]; simp
    unfold E at he
    simp only [eventually_curry_iff, eventually_const] at he
  let m := Ultrafilter.of E
  have hj : Tendsto Prod.snd (m : Filter (ℝ × I)) L :=
    tendsto_snd.mono_left ((Ultrafilter.of_le E).trans curry_le_prod)
  obtain ⟨G, hG⟩ := select_expansion h l ψ u v hf m (Ultrafilter.of_le E)
  obtain ⟨H, hH⟩ := select_expansion h l _ v u hg m (Ultrafilter.of_le E)
  obtain ⟨p, U, V, ha, hb, hc, hd, he⟩ := joint_limits h m (hu.comp hj) (hv.comp hj)
    (ψ ∘ Prod.snd) G t H (hj.eventually hp) hG hH
  exact moduli_of_bidirectional h t τ υ p ha U V hb hc hd he


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
