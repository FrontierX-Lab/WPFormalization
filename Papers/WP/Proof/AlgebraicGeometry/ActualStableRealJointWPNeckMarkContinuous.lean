import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkAligned

/-! Continuous marked uniformization along a path of a single moving puncture. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy.DiskTurn

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0



local notation "D₀" => ball (0 : ℂ) 1
variable (φ : ℂ → M) [ChartedSpace ℂ M]
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (ho : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ z)
local notation "χ₀" => invFunOn φ D₀

local notation "Ref" => CompleteSurface R.val
local notation "p₀" => referenceProjection R

variable (G : ℝ → CompleteSurface R.val ≃ₜ M)
    (hg : Continuous fun q : ℝ × CompleteSurface R.val => G q.1 q.2)

variable (w : ℝ → ℂ) (j : Fin n) (hw : Continuous w)
    (hm : ∀ t, w t ∈ ball (0 : ℂ) 1 ∧ w t ≠ 0)
    (hj : ∀ t, G t (referenceCentre P j) = φ (w t))
    (hk : ∀ i, i ≠ j → (∀ t, G t (referenceCentre P i) = G 0 (referenceCentre P i)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, φ z = G 0 (referenceCentre P i) → z = 0)
variable [T2Space M] [CompactSpace M]

variable [IsManifold 𝓘(ℂ) ∞ M]
    {g : ℕ} {D : ReferencePants R P g} (N : ClassicalFNCoordinates D 0)

omit [T2Space M] [CompactSpace M] in
theorem regularized_filling (j : Fin n) (hr : Regularized P E) :
    ∃ u : Raw, Tracked P E u ∧
      ∃ K : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (BorderedWP.markedImage u),
        ∀ i, K (E (referenceCentre P i)) = markedCentre u i := by
  obtain ⟨A,hA,ha⟩ := hr
  obtain ⟨ρ,H,he,ho,hf,hu⟩ := signed_marking P (ha j) (fun i => Or.inl (ha i))
  have hc := marked_ends P H hu
  let u : Raw := ⟨ρ,(actual_zero_mixedAdmissible_iff P ρ).mpr (admissible P ρ H he ho hc)⟩
  obtain ⟨K,hK,hK'⟩ := projected_filling u A H he hc hf
  exact ⟨u,tracked_along P E hA ⟨K,H,he,hK'⟩,K,fun i => by rw [hA.1 i,hK]⟩

include hi ho hg hw hm hj hk N in
theorem track_continuous (hr : Regularized P (G 0)) :
    ∃ u : ℝ → Raw, Continuous (BorderedWP.toMarkedClass ∘ u) ∧
      ∀ t, Tracked P (G t) (u t) ∧
        ∃ K : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (BorderedWP.markedImage (u t)),
          ∀ i, K (G t (referenceCentre P i)) = markedCentre (u t) i := by
  have hreg := regularized_all P G hg hr (slide_available P φ hi ho G w j hw hm hj hk)
  choose u hu using fun t => regularized_filling P (G t) j (hreg t)
  refine ⟨u,continuous_iff_continuousAt.mpr fun x => ?_,hu⟩
  obtain ⟨H,K,f,hs,hc,hz,hK,hD,h₀,hout,hal,hpos,he⟩ :=
    aligned_shifts P φ hi ho G hg w j hw hm hj hk x
  have hL (t : ℂ) : ∃ v : Raw, (∀ i, PositiveGerm (H t) (G x (referenceCentre P i))) →
      Tracked P ((G x).trans (H t)) v := by
    by_cases ht : ∀ i, PositiveGerm (H t) (G x (referenceCentre P i))
    · have h := regularized_step P (G x) _ (hreg x) (H t) ht (along_self P _)
      obtain ⟨v,hv⟩ := regularized_track P _ j h
      exact ⟨v,fun _ => hv⟩
    exact ⟨u x,fun h => (ht h).elim⟩
  choose v hv using hL
  have hv' := hpos.mono fun t ht => hv t ht
  have ha := smooth_tracked P (G x) φ hi ho hK hD hs hc N H h₀ hout hz he v hv'
  have hb : ContinuousAt (BorderedWP.toMarkedClass ∘ v) 0 :=
    chart_continuous P (intrinsicFN N) (u := BorderedWP.toMarkedClass ∘ v) ha
  let d (t : ℝ) := w t - w x
  have hd : Tendsto d (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using (hw.tendsto x).sub_const (w x)
  apply ContinuousAt.congr (f := (BorderedWP.toMarkedClass ∘ v) ∘ d)
    (show ContinuousAt ((BorderedWP.toMarkedClass ∘ v) ∘ d) x from by
      rw [ContinuousAt,comp_apply,show d x = 0 from sub_self _]
      exact hb.tendsto.comp hd)
  filter_upwards [hal,hd.eventually hv'] with t ht ht'
  exact tracked_unique P _ _ _ (tracked_along P _ ht ht') (hu t).1

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
