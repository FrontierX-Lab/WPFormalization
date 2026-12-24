import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistRegion

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

theorem waist_region_mono {k : X₁ → (Q).Orbits} {ε δ η : ℝ} {A : Set (Q).Orbits}
    (h : WaistRegion hr t k ε δ A) (he : η ≤ δ) : WaistRegion hr t k ε η A := by
  obtain ⟨W, hL, h'⟩ := h
  exact ⟨W, hL, fun m hm D F j hj => h' m hm D F j (hj.trans_le he)⟩

theorem waist_uniform (k : X₁ → (Q).Orbits) (ε : ℝ)
    (h : ∀ w, ∃ δ : ℝ, 0 < δ ∧ ∃ A ∈ 𝓝 w, WaistRegion hr t k ε δ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, ∃ A ∈ 𝓝 w, WaistRegion hr t k ε δ A := by
  let p := fun S : Set (Q).Orbits => ∃ δ : ℝ, 0 < δ ∧
    ∀ w ∈ S, ∃ A ∈ 𝓝 w, WaistRegion hr t k ε δ A
  let _ := Drop.compact hr
  suffices h' : p univ by
    obtain ⟨δ, hδ, hd⟩ := h'
    exact ⟨δ, hδ, fun w => hd w (mem_univ w)⟩
  refine (isCompact_univ (X := (Q).Orbits)).induction_on (p := p) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun _ hw => (notMem_empty _ hw).elim⟩
  · rintro _ _ hst ⟨δ, hδ, hd⟩
    exact ⟨δ, hδ, fun w hw => hd w (hst hw)⟩
  · rintro _ _ ⟨δ, hδ, hd⟩ ⟨e, he', he''⟩
    refine ⟨min δ e, lt_min hδ he', ?_⟩
    rintro w (hw | hw)
    · obtain ⟨A, hA, ha⟩ := hd w hw
      exact ⟨A, hA, waist_region_mono hr t ha (min_le_left _ _)⟩
    obtain ⟨A, hA, ha⟩ := he'' w hw
    exact ⟨A, hA, waist_region_mono hr t ha (min_le_right _ _)⟩
  intro w _
  obtain ⟨δ, hδ, A, hA, ha⟩ := h w
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hA), δ, hδ, ?_⟩
  exact fun z hz => ⟨A, mem_interior_iff_mem_nhds.mp hz, ha⟩

theorem smooth_lift {τ : Raw → Raw} {k : X₁ → (Q).Orbits}
    (hk : Reflected hr τ k) (m : X₁) : smoothPoint hr (k m) := by
  obtain ⟨r, _, hr'⟩ := hk.2.1 m
  rw [hr']
  let z := (raw_orbit hr r).choose
  obtain ⟨hs, _⟩ := (raw_orbit hr r).choose_spec
  exact ⟨z.1, z.2.val, z.2.property, hs, rfl⟩

theorem waist_periodic {τ : Raw → Raw} {k : X₁ → (Q).Orbits}
    (hk : Reflected hr τ k) {D : ReferencePants (R₁) (P₁) g}
    (F : ClassicalFNCoordinates D 0) (j : I₁) (m : X₁) :
    Periodic (fun a => k (waistTurn F j a m)) 1 := by
  intro a
  obtain ⟨u, hu, he'⟩ := hk.2.1 (waistTurn F j a m)
  exact (hk.2.2 _ u ((congrArg (forgetMarking (P₁) 0) hu).trans
    (waistTurn_periodic F j m a).symm)).trans he'.symm

set_option maxHeartbeats 750000 in
-- Restriction to a parameter neighborhood compares dependent lifts after uncurrying.
theorem waist_scale_local {τ : Raw → Raw} {k : X₁ → (Q).Orbits}
    (hk : Reflected hr τ k) {D : ReferencePants (R₁) (P₁) g}
    (F : ClassicalFNCoordinates D 0) (j : I₁) {ε δ : ℝ}
    (h : ∀ w, ∃ A ∈ 𝓝 w, WaistRegion hr t k ε δ A)
    {Z : Type} [TopologicalSpace Z] (f : Z → X₁) (hf : Continuous f)
    (hj : ∀ z, cuff D j (f z) < δ) (z : Z) :
    ∀ᶠ y in 𝓝 z, AtlasZero hr t (fun a => k (waistTurn F j a (f y))) ↔
      AtlasZero hr t (fun a => k (waistTurn F j a (f z))) := by
  obtain ⟨A, hA, W, hL, hW⟩ := h (k (f z))
  let U := {y | k (f y) ∈ A}
  have hU : U ∈ 𝓝 z := (hk.1.comp hf).continuousAt hA
  let α := fun (y : U) (a : ℝ) => k (waistTurn F j a (f y.val))
  have hc : Continuous (uncurry α) := hk.1.comp
    ((waist_joint hr F j).comp (f := fun v : U × ℝ => (f v.1.val, v.2))
    ((hf.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
  have hp (y : U) : Periodic (α y) 1 := waist_periodic hr hk F j (f y.val)
  have he' (y : U) (a) : α y a ∈ W ∧ smoothPoint hr (α y a) :=
    ⟨(hW (f y.val) y.property D F j (hj y.val)).1 a, smooth_lift hr hk (waistTurn F j a (f y.val))⟩
  have h₀ := hL α hc hp he' ⟨z, mem_of_mem_nhds hU⟩
  rw [eventually_iff, nhds_subtype, mem_comap] at h₀
  obtain ⟨B, hB, hb⟩ := h₀
  change B ∈ 𝓝 z at hB
  filter_upwards [hU, hB] with y hy hy'
  exact hb (a := ⟨y, hy⟩) hy'

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
