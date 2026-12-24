import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalGerm

/-! Opposite disk charts produce a reversal preserving the entire system of closed ends. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Reflection

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open RelativeHomeomorphGerm PlanarDiskCollarGerm
open WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Filling.Developing.Mirror

private theorem closedCylinderEnd_disjoint_interior {X ι : Type*} [TopologicalSpace X]
    {K : Set X} {L : ι → Type*} [∀ i, TopologicalSpace (L i)]
    (S : ClosedCylinderEnds K L) (i : ι) : Disjoint (_root_.interior K) (S.ends i) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  let j := S.chart i ⟨x,hy⟩
  have hj : j.1.val = 0 := (S.zero_iff i ⟨x,hy⟩).mp (interior_subset hx)
  let a (r : ℝ) : Ici (0 : ℝ) := ⟨max r 0,show 0 ≤ max r 0 from le_max_right _ _⟩
  let p (r : ℝ) := (S.chart i).symm (a r,j.2)
  have hp0 : (p 0).val = x := by
    have hJ : (a 0,j.2) = j := Prod.ext (Subtype.ext (by simpa [a] using hj.symm)) rfl
    change ((S.chart i).symm (a 0,j.2)).val = x
    rw [hJ,(S.chart i).symm_apply_apply]
  have hpC : Continuous (fun r => (p r).val) :=
    continuous_subtype_val.comp ((S.chart i).symm.continuous.comp
      (((continuous_id.max continuous_const).subtype_mk _).prodMk continuous_const))
  have hPoint : (p 0).val ∈ _root_.interior K := hp0.symm ▸ hx
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), (p r).val ∈ _root_.interior K :=
    hpC.continuousAt.eventually (isOpen_interior.mem_nhds hPoint)
  have hRight : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hpr⟩ := (hRight.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hh := (S.zero_iff i (p r)).mp (interior_subset hpr)
  change ((S.chart i) ((S.chart i).symm (a r,j.2))).1.val = 0 at hh
  rw [(S.chart i).apply_symm_apply] at hh
  change max r 0 = 0 at hh
  rw [max_eq_left hr.le] at hh
  exact hr.ne' hh

private theorem homeomorph_preserves_of_fixed_compl {X : Type*} [TopologicalSpace X]
    (G : X ≃ₜ X) (K : Set X) (hG : EqOn G id Kᶜ) : G '' K = K := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_contra h
    have he : G (G x) = G x := hG h
    exact h ((G.injective he).symm ▸ hx)
  · intro x hx
    obtain ⟨y,hy⟩ := G.surjective x
    exact ⟨y,by
      by_contra h
      have he : G y = y := hG h
      exact h ((he.symm.trans hy).symm ▸ hx),hy⟩


variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

local notation "ρ" => OrbitSurface.projection Δ

theorem reversed_candidates {X : Type*} [TopologicalSpace X]
    {ι : Type*} {K : Set (OrbitSurface Δ)}
    {L : ι → Type*} [∀ i, TopologicalSpace (L i)]
    (T : ClosedCylinderEnds K L)
    (p : OpenPartialHomeomorph ℂ X) (H : Bool → X ≃ₜ OrbitSurface Δ) (b : ℝ)
    (hp : 0 ∈ p.source) (hc : H false (p 0) ∈ _root_.interior K)
    (hr : ∀ᶠ w in 𝓝 (0 : ℂ), H true (p w) = H false (p (reflectedAtPhase b w))) :
    ∃ (A : X ≃ₜ OrbitSurface Δ) (a : PSL2) (x : ℍ) (i : Bool),
      ρ x ∈ _root_.interior K ∧ (∀ c, ∀ z, H i z ∈ T.ends c → A z = H i z) ∧
      (∀ B : Set X, H i '' B = K → A '' B = K) ∧
      ∀ᶠ y in 𝓝 x, ρ (vertical (a • y)) = A ((H false).symm (ρ y)) := by
  obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective Δ (H false (p 0))
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq PSL2 x (vertical x)
  obtain ⟨E,hE,hNear⟩ := mirror_chart_between Δ Δ a x
  let s := p.trans (H false).toOpenPartialHomeomorph
  have hs : 0 ∈ s.source := ⟨hp,mem_univ _⟩
  have hxs : ρ x = s 0 := hx
  let q := s.trans E
  have hq : 0 ∈ q.source := ⟨hs,show s 0 ∈ E.source from hxs ▸ hE⟩
  have hq0 : H false (p 0) = q 0 := by
    change H false (p 0) = E (H false (p 0))
    rw [← hx,Filter.EventuallyEq.eq_of_nhds hNear,ha,vertical_twice]
  obtain ⟨W,B,hW,hB,hb⟩ := exists_compact_correction_matching_reflected_candidates
    p q (H false) (H true) b (_root_.interior K) isOpen_interior hp hq hq0 (hq0 ▸ hc) hr
  have hBase : ∃ i, B = (H i).trans W := hB.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨i,hi⟩ := hBase
  refine ⟨B,a,x,i,hx ▸ hc,?_,?_,?_⟩
  · intro c z hz
    rw [hi]
    exact hW (fun h => Set.disjoint_left.mp
      (closedCylinderEnd_disjoint_interior T c) h hz)
  · intro C hC
    rw [hi,show ((H i).trans W : X → OrbitSurface Δ) = W ∘ H i from rfl, image_comp,hC]
    exact homeomorph_preserves_of_fixed_compl W K (hW.mono (compl_subset_compl.mpr interior_subset))
  · have hy : Tendsto ρ (𝓝 x) (𝓝 (s 0)) :=
      hxs ▸ (OrbitSurface.continuous_projection Δ).continuousAt
    have hs' : Tendsto s.symm (𝓝 (s 0)) (𝓝 0) := by
      simpa only [s.left_inv hs] using (s.symm.continuousAt (s.map_source hs)).tendsto
    filter_upwards [hy.eventually (hs'.eventually hb),
      hy.eventually (s.open_target.mem_nhds (s.map_source hs)),hNear] with y hB hy hE
    have he : s (s.symm (ρ y)) = ρ y := s.right_inv hy
    have he' : p (s.symm (ρ y)) = (H false).symm (ρ y) :=
      (H false).injective (he.trans ((H false).apply_symm_apply _).symm)
    change B (p (s.symm (ρ y))) = E (s (s.symm (ρ y))) at hB
    rw [he',he] at hB
    exact hE.symm.trans hB.symm

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
