import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSmallMoment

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

theorem orbitPatch_closed (i : J₀) {U : Set V} (hU : IsCompact U) (hs : U ⊆ D₀ i) :
    IsClosed (orbitPatch hr i U) := by
  let _ := orbit_hausdorff (S₀)
  let _ := isCompact_iff_compactSpace.mp hU
  have hc : Continuous (fun y : U => (Q).orbit ⟨i, y.val, hs y.property⟩) :=
    (Q).orbit_continuous.comp (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))
  convert (isCompact_range hc).isClosed using 1
  ext w
  constructor
  · rintro ⟨y, hy, _, he⟩
    exact ⟨⟨y, hy⟩, he⟩
  rintro ⟨⟨y, hy⟩, he⟩
  exact ⟨y, hy, hs hy, he⟩

set_option maxHeartbeats 800000 in
-- Isolating one orbit requires comparing two representatives in a dependent chart.
theorem atlas_away_piece (w : (Q).Orbits) (v : Cutoff Q)
    (h : ∀ x, ∀ hx : x ∈ D₀ v.target, (Q).orbit ⟨v.target, x, hx⟩ = w →
      transverseCoord hr t v.target x ≠ 0) :
    ∃ W ∈ 𝓝 w, ∀ (γ : ℝ → (Q).Orbits) (b : ℝ → V), (∀ a, γ a ∈ W) →
      b 0 ∈ v.support → TransverseLift hr v.target γ b →
        ZeroWinding (fun a => transverseCoord hr t v.target (b a)) := by
  let i := v.target
  let good := fun U : Set V => ∃ W ∈ 𝓝 w, ∀ (γ : ℝ → (Q).Orbits) (b : ℝ → V),
    (∀ a, γ a ∈ W) → b 0 ∈ U → TransverseLift hr i γ b →
      ZeroWinding (fun a => transverseCoord hr t i (b a))
  refine v.compact.induction_on (p := good) ?_ ?_ ?_ ?_
  · exact ⟨_, univ_mem, fun _ _ _ h₀ => (notMem_empty _ h₀).elim⟩
  · rintro _ _ hst ⟨W, hW, H⟩
    exact ⟨W, hW, fun γ b hγ hb => H γ b hγ (hst hb)⟩
  · rintro _ _ ⟨W, hW, H⟩ ⟨D, hD, G⟩
    refine ⟨_, inter_mem hW hD, ?_⟩
    intro γ b hγ hb
    exact hb.elim (H γ b (fun a => (hγ a).1)) (G γ b (fun a => (hγ a).2))
  intro x hx
  have hy : x ∈ D₀ i := v.inside hx
  by_cases he : (Q).orbit ⟨i, x, hy⟩ = w
  · have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (transverseCoord hr t i) y :=
      ((Q i).coordinates.isOpen.eventually_mem hy).mono fun _ hy' => transverse_cont hr t hy'
    obtain ⟨R, hR⟩ := frame_log hc (h x hy he)
    obtain ⟨K, hK, hc', hr', hs, hk⟩ := isolate_point (S₀) hy hR
    have ha : (orbitPatch hr i (K \ _root_.interior K))ᶜ ∈ 𝓝 w := by
      apply (orbitPatch_closed hr i (hc'.diff isOpen_interior)
        (sdiff_subset.trans hs)).isOpen_compl.mem_nhds
      rintro ⟨u, ⟨hu, hv⟩, ht, hu'⟩
      have hu₀ := hk u hu (((Q).orbit_eq ⟨i, x, hy⟩ ⟨i, u, ht⟩).mp (he.trans hu'.symm))
      exact hv (hu₀.symm ▸ mem_interior_iff_mem_nhds.mpr hK)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hK), _, ha, ?_⟩
    rintro γ b hγ hb ⟨hcb, ⟨k, hk₀, hp⟩, hl⟩
    have hm (a) : b a ∈ K := by
      by_contra hh
      obtain ⟨u, hu, hv⟩ := Surface.Realizable.hit_boundary hcb hc'.isClosed hb hh
      obtain ⟨ht, ht'⟩ := hl u
      exact hγ u ⟨b u, ⟨hu, hv⟩, ht, ht'⟩
    exact ⟨fun a => R (b a), k, continuous_iff_continuousAt.mpr fun a =>
      (hr' (hm a)).1.comp hcb.continuousAt, hk₀, fun a => (hr' (hm a)).2,
      fun a => congrArg R (hp a)⟩
  obtain ⟨K, hK, _, _, hs, _⟩ := isolate_point (S₀) hy univ_mem
  let _ := orbit_hausdorff (S₀)
  have hh : Continuous (fun y : (D₀ i) => (Q).orbit ⟨i, y⟩) :=
    (Q).orbit_continuous.comp continuous_sigmaMk
  have hn := hh.continuousAt (x := ⟨x, hy⟩)
    (isClosed_singleton.isOpen_compl.mem_nhds (show (Q).orbit ⟨i, x, hy⟩ ∉ {w} from he))
  rw [nhds_subtype, Filter.mem_map, mem_comap] at hn
  obtain ⟨A, hA, hsub⟩ := hn
  obtain ⟨B, ⟨hB, hc'⟩, hi⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem hK hA)
  have ha : (orbitPatch hr i B)ᶜ ∈ 𝓝 w := by
    apply (orbitPatch_closed hr i hc' (fun _ hb => hs (hi hb).1)).isOpen_compl.mem_nhds
    rintro ⟨u, hu, h₀, hu'⟩
    exact hsub (a := ⟨u, h₀⟩) (hi hu).2 hu'
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hB, _, ha, ?_⟩
  rintro γ b hγ hb ⟨_, _, hl⟩
  obtain ⟨ht, ht'⟩ := hl 0
  exact (hγ 0 ⟨b 0, hb, ht, ht'⟩).elim

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
