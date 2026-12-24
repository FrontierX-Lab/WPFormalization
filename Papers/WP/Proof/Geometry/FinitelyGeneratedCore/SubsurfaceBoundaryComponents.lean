import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.RegularCompactSubsurface
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! The actual boundary of the compact original patch has finitely many components. -/

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel

theorem complex_halfplane_frontier :
    frontier {z : ℂ | 0 ≤ z.im} = {z : ℂ | z.im = 0} := by
  let H := Complex.equivRealProdCLM.toHomeomorph
  have h : H ⁻¹' ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)) = {z : ℂ | 0 ≤ z.im} := by
    ext z
    change (z.re ∈ (univ : Set ℝ) ∧ z.im ∈ Ici (0 : ℝ)) ↔ 0 ≤ z.im
    simp
  rw [←h,←H.preimage_frontier,frontier_univ_prod_eq,frontier_Ici]
  ext z
  change (z.re ∈ (univ : Set ℝ) ∧ z.im ∈ ({0} : Set ℝ)) ↔ z.im = 0
  simp

private theorem isConnected_real_axis_disk {ε : ℝ} (hε : 0 < ε) :
    IsConnected (ball (0 : ℂ) ε ∩ {z : ℂ | z.im = 0}) := by
  have hEq : ((↑) : ℝ → ℂ) '' Ioo (-ε) ε = ball (0 : ℂ) ε ∩ {z : ℂ | z.im = 0} := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨?_,Complex.ofReal_im t⟩
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      exact ht
    · rintro ⟨hz,hz0⟩
      have hReal : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using hz0.symm)
      refine ⟨z.re,?_ ,hReal⟩
      change -ε < z.re ∧ z.re < ε
      rw [←abs_lt,←Real.norm_eq_abs,←Complex.norm_real,hReal]
      simpa only [mem_ball,dist_zero_right] using hz
  rw [←hEq]
  exact (isConnected_Ioo (by linarith)).image _ Complex.continuous_ofReal.continuousOn

private theorem boundary_connected_neighborhood {X : Type*} [TopologicalSpace X]
    {K : Set X} {q : X} (_hq : q ∈ frontier K) (e : OpenPartialHomeomorph X ℂ)
    (hqe : q ∈ e.source) (heq : e q = 0)
    (hK : ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im) :
    ∃ U : Set X, IsOpen U ∧ q ∈ U ∧ IsConnected (U ∩ frontier K) := by
  have hImage : e.IsImage K {z : ℂ | 0 ≤ z.im} :=
    fun _ hy => (hK _ hy).symm
  have hBound := hImage.frontier
  rw [complex_halfplane_frontier] at hBound
  have h0 : 0 ∈ e.target := heq ▸ e.map_source hqe
  obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds h0)
  let U := e.source ∩ e ⁻¹' ball (0 : ℂ) ε
  let T := ball (0 : ℂ) ε ∩ {z : ℂ | z.im = 0}
  have hTS : T ⊆ e.target := inter_subset_left.trans hSub
  have hEq : e.symm '' T = U ∩ frontier K := by
    apply Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      have hwT := hTS hw
      refine ⟨⟨e.map_target hwT,?_⟩,(hBound.symm_apply_mem_iff hwT).mpr hw.2⟩
      change e (e.symm w) ∈ ball (0 : ℂ) ε
      rw [e.right_inv hwT]
      exact hw.1
    · rintro y ⟨hyU,hyK⟩
      exact ⟨e y,⟨hyU.2,(hBound.apply_mem_iff hyU.1).mpr hyK⟩,e.left_inv hyU.1⟩
  refine ⟨U,e.isOpen_inter_preimage isOpen_ball,
    ⟨hqe,by rw [mem_preimage,heq]; exact mem_ball_self hε⟩,?_⟩
  rw [←hEq]
  exact (isConnected_real_axis_disk hε).image _ (e.continuousOn_symm.mono hTS)

/-- Compactness and the actual half-plane atlas imply a finite catalog of
the actual frontier's connected components. -/
theorem finite_boundary_components_of_compact_halfplane_charts {X : Type*} [TopologicalSpace X]
    [T2Space X] (K : Set X) (hK : IsCompact K)
    (hCharts : ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph X ℂ,
      q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im) :
    Finite (ConnectedComponents (frontier K)) := by
  classical
  let B := frontier K
  have hBC : IsCompact B := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  have hN (q : B) : ∃ U : Set X, IsOpen U ∧ q.val ∈ U ∧ IsConnected (U ∩ B) := by
    obtain ⟨e,he,heq,hMem⟩ := hCharts q q.property
    exact boundary_connected_neighborhood q.property e he heq hMem
  choose U hU hQU hC using hN
  have hCover : B ⊆ ⋃ q : B, U q := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hQU ⟨x,hx⟩⟩
  obtain ⟨T,hT⟩ := hBC.elim_finite_subcover U hU hCover
  let p : ↥T → ConnectedComponents B := fun t => t.val
  refine Finite.of_surjective p ?_
  intro k
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe k
  obtain ⟨q,hqT,hxU⟩ := mem_iUnion₂.mp (hT x.property)
  let U' := (Subtype.val : B → X) ⁻¹' U q
  have hImg : Subtype.val '' U' = U q ∩ B := by
    rw [image_preimage_eq_inter_range,Subtype.range_coe]
  have hC' : IsPreconnected U' :=
    IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp (hImg.symm ▸ (hC q).isPreconnected)
  have hMem : x ∈ connectedComponent q :=
    hC'.subset_connectedComponent (show q ∈ U' from hQU q) hxU
  exact ⟨⟨q,hqT⟩,(ConnectedComponents.coe_eq_coe').mpr hMem |>.symm⟩

/-- The compact regular original radius carrier has a finite physical boundary
component set and a connected lift of its original interior. -/
theorem original_compact_subsurface_has_finite_boundary_components
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ) :
    letI := CoherentLift.lift_discrete Γ l
    letI := CoherentLift.lift_free Γ l
    ∃ K : Set (OrbitSurface l.group), IsCompact K ∧ closure (interior K) = K ∧
      IsPathConnected (OrbitSurface.projection l.group ⁻¹' interior K) ∧
      Finite (ConnectedComponents (frontier K)) ∧
      ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph (OrbitSurface l.group) ℂ,
        q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  obtain ⟨z,r,_,hC,_,hReg,hPC,_,hB⟩ := original_compact_regular_subsurface Γ l hfg hnc
  exact ⟨closedBall (OrbitSurface.projection l.group z) r,hC,hReg,hPC,
    finite_boundary_components_of_compact_halfplane_charts _ hC hB,hB⟩

end WP.V5.Stage1.FGCore
