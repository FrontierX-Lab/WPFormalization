import Papers.WP.Proof.Local.ParabolicCut.RegionGeometry
import Papers.WP.Proof.Local.CutTree.Regions

/-! Actual parabolic ellipticity in the actual finite-geodesic cut action.
This proof constructs an invariant connected small-displacement region
avoiding the cut. No peripheral-or-elliptic assertion is an input field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.ParabolicCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

theorem smallRegions_avoid_cut : ∃ e : ℝ, 0 < e ∧
    ∀ g : Deck Gamma, g ≠ 1 → smallRegion (g : PSL2) e ⊆ cutOpen Gamma cut := by
  obtain ⟨ε, hε, hgap⟩ := cut_uniform_gap Gamma cut
  refine ⟨ε/4, by positivity, ?_⟩
  intro g hg z hz hcut
  have hh := hgap z hcut g hg
  change dist z ((g : PSL2) • z) < 2*(ε/4) at hz
  linarith

theorem connected_region_in_component (W : Set ℍ) (hne : W.Nonempty)
    (hpre : IsPreconnected W) (hsub : W ⊆ cutOpen Gamma cut) :
    ∃ c : Vertex Gamma cut, W ⊆ componentRegion Gamma cut c := by
  obtain ⟨z, hz⟩ := hne
  let : PreconnectedSpace W := Subtype.preconnectedSpace hpre
  let f : W → CutPoint Gamma cut := fun w => ⟨w.val, hsub w.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  refine ⟨ConnectedComponents.mk (f ⟨z, hz⟩), ?_⟩
  intro w hw
  refine ⟨hsub hw, ?_⟩
  apply ConnectedComponents.coe_eq_coe'.mpr
  have hww : (⟨w, hw⟩ : W) ∈ connectedComponent (⟨z, hz⟩ : W) := by
    simp only [PreconnectedSpace.connectedComponent_eq_univ, mem_univ]
  exact hf.mapsTo_connectedComponent ⟨z, hz⟩ hww

/-- Any nonidentity actual PSL deck element represented by a trace-±2 SL
matrix fixes a genuine component. Only ONE element is lifted; no subgroup
SL lift, cusp atlas or classical ellipticity premise is assumed. -/
theorem parabolic_fixes_component (g : Deck Gamma) (hne : g ≠ 1)
    (ht : ∃ A : SL(2, ℝ), (QuotientGroup.mk A : PSL2) = (g : PSL2) ∧
      |Matrix.trace A.val| = 2) :
    ∃ c : Vertex Gamma cut, componentAction Gamma cut g c = c := by
  obtain ⟨e, he, havoid⟩ := smallRegions_avoid_cut Gamma cut
  obtain ⟨hregion, hpre⟩ := smallRegion_trace_two (g : PSL2) ht e he
  obtain ⟨c, hc⟩ := connected_region_in_component Gamma cut _ hregion hpre (havoid g hne)
  obtain ⟨z, hz⟩ := hregion
  refine ⟨c, mem_componentStabilizer_of_point Gamma cut c g z (hc hz) ?_⟩
  exact hc ((smallRegion_invariant (g : PSL2) e z).mpr hz)

end WP.V5.Local.ParabolicCut
