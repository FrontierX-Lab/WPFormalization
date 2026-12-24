import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedPlane
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCell

/-! Exhaustion and normal limits preserve the fixed correspondence of deck words. -/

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
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0

local notation "B₁" => Metric.ball (0 : ℂ) 1
local notation "I₀" => UpperHalfPlane.I

variable {I : Type} (l : Ultrafilter I)
local notation "L" => (l : Filter I)


theorem based_transfer_limit (τ υ : I → Raw) {τ₀ υ₀ : Raw}
    (hτ : Tendsto τ L (𝓝 τ₀)) (hυ : Tendsto υ L (𝓝 υ₀))
    (ψ : γ ≃* γ) {D : Set ℍ} (hd : IsCompact D)
    (ht : ∀ K, IsCompact K → ∀ᶠ j in L, BasedTransfers h (τ j) (υ j) ψ K D) :
    ∃ U : ℍ → ℍ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ U ∧
      ∀ a z, U (τ₀.val.hom a • z) = υ₀.val.hom (ψ a) • U z := by
  classical
  let E := (atTop : Filter ℝ).curry L
  have : E.NeBot := by
    refine ⟨fun hE => ?_⟩
    have he : ∀ᶠ _ in E, False := by rw [hE]; simp
    unfold E at he
    simp only [eventually_curry_iff,eventually_const] at he
  let m := Ultrafilter.of E
  let K (p : ℝ × I) := closedBall I₀ p.1
  let P (p : ℝ × I) (f : ℍ → ℍ) :=
    f I₀ ∈ D ∧ (∀ z ∈ K p, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z) ∧
      ∀ a : γ, ∀ z ∈ K p, (τ p.2).val.hom a • z ∈ K p →
        f ((τ p.2).val.hom a • z) = (υ p.2).val.hom (ψ a) • f z
  let f (p : ℝ × I) := Classical.epsilon (P p)
  have hf : ∀ᶠ p in (m : Filter (ℝ × I)), P p (f p) := by
    apply Eventually.filter_mono (Ultrafilter.of_le E)
    unfold E
    rw [eventually_curry_iff]
    refine Eventually.of_forall fun r => ?_
    filter_upwards [ht _ (isCompact_closedBall I₀ r)] with j hj
    obtain ⟨s,F,_,hk,hF,ha,he⟩ := hj
    exact Classical.epsilon_spec (p := P (r,j))
      ⟨F,hF,fun z hz => ha z (hk hz),fun a z hz hy => he a z (hk hz) (hk hy)⟩
  have hr : Tendsto Prod.fst (m : Filter (ℝ × I)) atTop :=
    tendsto_fst.mono_left ((Ultrafilter.of_le E).trans curry_le_prod)
  have hj : Tendsto Prod.snd (m : Filter (ℝ × I)) L :=
    tendsto_snd.mono_left ((Ultrafilter.of_le E).trans curry_le_prod)
  have ha (W : Set ℍ) (hw : IsCompact W) :
      ∀ᶠ p in (m : Filter (ℝ × I)), ∀ z ∈ W, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (f p) z := by
    obtain ⟨b,hb⟩ := hw.isBounded.subset_closedBall I₀
    filter_upwards [hf,hr.eventually (eventually_ge_atTop b)] with p hp h z hz
    exact hp.2.1 z (closedBall_subset_closedBall h (hb hz))
  obtain ⟨U,hU,hj'⟩ := based_plane_limit m f ha hd (hf.mono fun _ h => h.1)
  refine ⟨U,hU,fun a z => ?_⟩
  have h₁ : Continuous (fun t : Raw => t.val.hom a) :=
    (BorderedSource.continuous_representation_evaluation R₀ a).comp continuous_subtype_val
  have h₂ : Continuous (fun t : Raw => t.val.hom (ψ a)) :=
    (BorderedSource.continuous_representation_evaluation R₀ (ψ a)).comp continuous_subtype_val
  have h₃ := ((h₁.tendsto τ₀).comp (hτ.comp hj)).smul (tendsto_const_nhds (x := z))
  have h₄ := ((h₂.tendsto υ₀).comp (hυ.comp hj)).smul (hj' (tendsto_const_nhds (x := z)))
  have ht' := h₃.dist (tendsto_const_nhds (x := I₀))
  apply tendsto_nhds_unique (hj' h₃)
  refine h₄.congr' ?_
  let d := dist (τ₀.val.hom a • z) I₀ + 1
  have hn : dist (τ₀.val.hom a • z) I₀ < d := lt_add_one _
  filter_upwards [hf,hr.eventually (eventually_ge_atTop (dist z I₀)),
    ht'.eventually (gt_mem_nhds hn),hr.eventually (eventually_ge_atTop d)] with p hp hz hy hd
  exact (hp.2.2 a z (mem_closedBall.mpr hz) (mem_closedBall.mpr ((le_of_lt hy).trans hd))).symm

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
