import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistOpen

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

def smoothPoint (w : (Q).Orbits) : Prop :=
  ∃ i y, ∃ (hy : y ∈ D₀ i), Smooth ((Q).curve i y).prestable.projection ∧ (Q).orbit ⟨i, y, hy⟩ = w

def AtlasLocal (W : Set (Q).Orbits) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (α : Z → ℝ → (Q).Orbits),
    Continuous (uncurry α) → (∀ z, Periodic (α z) 1) →
    (∀ z a, α z a ∈ W ∧ smoothPoint hr (α z a)) →
    ∀ z, ∀ᶠ y in 𝓝 z, AtlasZero hr t (α y) ↔ AtlasZero hr t (α z)

set_option maxHeartbeats 1200000 in
-- The canonical lifted family is compared to all compact supports simultaneously.
theorem atlas_collision (l : Fin (Drop.finite hr).choose) {x : V}
    (hx : x ∈ D₀((H₀).piece l).target)
    (hs : ((H₀).piece l).support ∈ 𝓝 x)
    (hz : transverseCoord hr t ((H₀).piece l).target x = 0) :
    ∃ W ∈ 𝓝 ((Q).orbit ⟨((H₀).piece l).target, x, hx⟩), AtlasLocal hr t W := by
  let i := ((H₀).piece l).target
  choose U hU hu using (fun j => atlas_transfer hr t i hx hz ((H₀).piece j))
  obtain ⟨A, hA, B, hB, hl⟩ := collision_family hr i hx t hz _
    (inter_mem hs (eventually_all.mpr (show ∀ j, ∀ᶠ y in 𝓝 x, y ∈ U j from hU)))
  have hn : orbitPatch hr i (_root_.interior A) ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩) :=
    (orbitPatch_open hr i isOpen_interior).mem_nhds
      ⟨x, mem_interior_iff_mem_nhds.mpr hA, hx, rfl⟩
  refine ⟨_, inter_mem hB hn, ?_⟩
  intro Z _ α hc hp h z
  apply orbitPatch_lift hr i isOpen_interior (fun y => α y 0)
    (hc.comp (continuous_id.prodMk continuous_const)) z (h z 0).1.2 (fun y => AtlasZero hr t (α y))
  intro T _ q u hq hu' h'
  obtain ⟨b, hb, _, hk, he⟩ := hl u (fun w => α (q w)) hu'
    (hc.comp ((hq.comp continuous_fst).prodMk continuous_snd)) (fun w => hp (q w))
    (fun w => ⟨interior_subset (h' w).1, (h' w).2⟩)
    (fun w a => ⟨(h (q w) a).1.1, (h (q w) a).2⟩)
  let f := fun w a => transverseCoord hr t i (b w a)
  have hi (w a) : b w a ∈ D₀ i := ((H₀).piece l).inside (he w a).1.1
  have hf : Continuous (uncurry f) :=
    continuous_iff_continuousAt.mpr fun y => (transverse_cont hr t
      (hi y.1 y.2)).comp (f := uncurry b) hb.continuousAt
  have hn' (w a) : f w a ≠ 0 := by
    obtain ⟨_, _, hs'⟩ := (he w a).2
    exact transverse_neq hr t (hi w a) hs'
  have hk' (w) : ∃ k : ℕ, 0 < k ∧ ∀ᶠ v in 𝓝 w, Periodic (f v) (k : ℝ) := by
    obtain ⟨k, hk₀, hk₁⟩ := hk w
    exact ⟨k, hk₀, hk₁.mono fun _ hv a => congrArg (transverseCoord hr t i) (hv a)⟩
  have H (w) : AtlasZero hr t (α (q w)) ↔ ZeroWinding (f w) := by
    have H' : TransverseLift hr i (α (q w)) (b w) := by
      obtain ⟨k, hk₀, hk₁⟩ := hk w
      refine ⟨hb.comp (continuous_const.prodMk continuous_id), ⟨k, hk₀, hk₁.self_of_nhds⟩, ?_⟩
      intro a
      obtain ⟨h₁, h₂, _⟩ := (he w a).2
      exact ⟨h₁, h₂⟩
    refine ⟨fun h₀ => h₀ l (b w) (he w 0).1.1 H', ?_⟩
    intro hw j c h₀ h₁
    apply hu j _ (b w) c H' _ h₀ h₁ hw
    intro a
    obtain ⟨_, _, hs'⟩ := (he w a).2
    exact ⟨(he w a).1.2 j, hs'⟩
  intro w
  filter_upwards [zeroWinding_local w f hf hn' hk'] with v hv
  exact (H v).trans (hv.trans (H w).symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
