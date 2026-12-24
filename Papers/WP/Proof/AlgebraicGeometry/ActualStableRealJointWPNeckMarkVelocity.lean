import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkDisplace

/-! Translate the moving label while all retained marked germs are fixed. -/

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

include hi ho hw hm hj hk in
theorem translate_near (x : ℝ) :
    ∃ (U : Set ℝ) (H : ℂ → M ≃ₜ M) (K : Set ℂ) (f : ℂ → ℂ),
      U ∈ 𝓝 x ∧ Convex ℝ U ∧ HasCompactSupport f ∧ ContDiff ℝ 1 f ∧
      Continuous (fun q : ℂ × M => H q.1 q.2) ∧ (∀ z, H 0 z = z) ∧
      IsClosed (φ '' K) ∧ K ⊆ D₀ ∧ 0 ∉ K ∧ (∀ t, EqOn (H t) id (φ '' K)ᶜ) ∧
      (∀ s ∈ U, ∀ t ∈ U, ∀ i, H (w t - w s) (G s (referenceCentre P i)) =
        G t (referenceCentre P i) ∧ PositiveGerm (H (w t - w s)) (G s (referenceCentre P i))) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ D₀, H t (φ z) = φ (z + t * f z) ∧ z + t * f z ∈ D₀ := by
  obtain ⟨H,K,V,f,hK,hD,h₀,hV,hf,hf',hc,hz,hout,hin,hf''⟩ :=
    local_disks φ hi ho (hm x).1 (hm x).2
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hw.continuousAt.preimage_mem_nhds hV)
  have hh : IsClosed (φ '' K) :=
    (hK.image_of_continuousOn (show ContinuousOn φ K from fun z hz' =>
      (ho z (hD hz')).continuousAt.continuousWithinAt)).isClosed
  refine ⟨ball x r,H,K,f,ball_mem_nhds _ hr,convex_ball _ _,hf,hf',hc,hz,hh,hD,h₀,hout,?_,hf''⟩
  intro s hs t ht i
  by_cases h : i = j
  · rw [h,hj,hj]
    exact hin _ (hu hs) _ (hu ht)
  obtain ⟨hl,he⟩ := hk i h
  rw [hl,hl t]
  have hn : G 0 (referenceCentre P i) ∉ φ '' K := by
    rintro ⟨z,hz',hz''⟩
    exact h₀ (he _ (hD hz') hz'' ▸ hz')
  refine ⟨hout _ hn,PositiveGerm.transfer (E := Homeomorph.refl M)
    (Eventually.of_forall fun _ => contMDiffAt_id) ?_⟩
  filter_upwards [hh.isOpen_compl.eventually_mem hn] with u hu' using hout _ hu'

include hi ho hw hm hj hk in
theorem slide_available : LocalSlide P G := by
  intro x
  obtain ⟨U,H,_,_,hu,hc,_,_,hh,hz,_,_,_,_,h,_⟩ :=
    translate_near P φ hi ho G w j hw hm hj hk x
  refine ⟨U,hu,hc,fun t ht => ⟨fun s => H (w t - w s),?_,?_,fun s hs => h s hs t ht⟩⟩
  · exact hh.comp ((continuous_const.sub (hw.comp continuous_fst)).prodMk continuous_snd)
  intro z
  dsimp
  rw [sub_self,hz]

end Monodromy.DiskTurn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
