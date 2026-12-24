import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.SubsurfaceBoundaryComponents

/-! Finiteness of genuine exterior components at the compact carrier. -/

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel

/-- Every exterior component of a nonempty closed set in a path-connected
space approaches the genuine frontier. The first time of an actual
connecting path gives the contact. -/
theorem outside_component_reaches_frontier {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] {K : Set X} (hK : IsClosed K) (hNon : K.Nonempty) (y : ↥(Kᶜ : Set X)) :
    ∃ q ∈ frontier K, q ∈ closure (connectedComponentIn Kᶜ y.val) := by
  obtain ⟨v,hv⟩ := hNon
  let p := (PathConnectedSpace.joined y.val v).somePath
  let M := p ⁻¹' K
  have hM : IsCompact M := (hK.preimage p.continuous).isCompact
  have h1 : (1 : unitInterval) ∈ M := by
    change p 1 ∈ K
    rwa [p.target]
  obtain ⟨t,ht,htLeast⟩ := hM.exists_isLeast ⟨1,h1⟩
  have h0 : (0 : unitInterval) < t := by
    apply lt_of_le_of_ne (by simp)
    intro he
    have hh : p 0 ∈ K := he.symm ▸ ht
    rw [p.source] at hh
    exact y.property hh
  let U := Iio t
  have ho : p '' U ⊆ Kᶜ := by
    rintro _ ⟨s,hs,rfl⟩
    intro h
    exact not_le_of_gt hs (htLeast h)
  have hP : IsPreconnected (p '' U) :=
    (isPreconnected_Iio : IsPreconnected U).image p p.continuous.continuousOn
  have hpY : y.val ∈ p '' U := ⟨0,h0,p.source⟩
  have hc : p '' U ⊆ connectedComponentIn Kᶜ y.val := hP.subset_connectedComponentIn hpY ho
  have htc : t ∈ closure U := by
    have hCl : closure (Iio t) = Iic t := closure_Iio' (show (Iio t).Nonempty from ⟨0,h0⟩)
    change t ∈ closure (Iio t)
    rw [hCl]
    exact mem_Iic.mpr le_rfl
  have hpc : p t ∈ closure (connectedComponentIn Kᶜ y.val) :=
    closure_mono hc (image_closure_subset_closure_image p.continuous ⟨t,htc,rfl⟩)
  refine ⟨p t,⟨subset_closure ht,?_⟩,hpc⟩
  intro hInt
  have hOut := closure_mono (connectedComponentIn_subset Kᶜ y.val) hpc
  rw [closure_compl] at hOut
  exact hOut hInt

/-- In a physical half-plane chart, a small honest ambient neighborhood
meets the exterior in one connected open half-disk. -/
theorem connected_exterior_neighborhood {X : Type*} [TopologicalSpace X]
    {K : Set X} {q : X} (e : OpenPartialHomeomorph X ℂ)
    (hqe : q ∈ e.source) (heq : e q = 0)
    (hK : ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im) :
    ∃ U : Set X, IsOpen U ∧ q ∈ U ∧ IsConnected (U ∩ Kᶜ) := by
  have hImage : e.IsImage K {z : ℂ | 0 ≤ z.im} :=
    fun _ hy => (hK _ hy).symm
  have hNeg := hImage.compl
  have h0 : 0 ∈ e.target := heq ▸ e.map_source hqe
  obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds h0)
  let U := e.source ∩ e ⁻¹' ball (0 : ℂ) ε
  let T := ball (0 : ℂ) ε ∩ {z : ℂ | z.im < 0}
  have hTSub : T ⊆ e.target := inter_subset_left.trans hSub
  have hTConv : Convex ℝ T := (convex_ball _ _).inter
    ((convex_Iio (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)
  have hTNon : T.Nonempty := by
    let z : ℂ := -(ε / 2) • Complex.I
    have hNorm : ‖z‖ = ε / 2 := by
      rw [show z = -(ε / 2) • Complex.I from rfl,norm_smul,Complex.norm_I,mul_one,
        Real.norm_eq_abs,abs_neg,abs_of_nonneg (half_pos hε).le]
    refine ⟨z,⟨?_,?_⟩⟩
    · rw [mem_ball,dist_zero_right,hNorm]
      exact half_lt_self hε
    · change z.im < 0
      simp only [z,Complex.smul_im,smul_eq_mul,Complex.I_im,mul_one]
      linarith
  have hEq : e.symm '' T = U ∩ Kᶜ := by
    apply Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      have hwT := hTSub hw
      refine ⟨⟨e.map_target hwT,?_⟩,(hNeg.symm_apply_mem_iff hwT).mpr ?_⟩
      · change e (e.symm w) ∈ ball (0 : ℂ) ε
        rw [e.right_inv hwT]
        exact hw.1
      · change ¬0 ≤ w.im
        exact not_le_of_gt (show w.im < 0 from hw.2)
    · rintro y ⟨hyU,hyC⟩
      have hneg : ¬0 ≤ (e y).im := (hNeg.apply_mem_iff hyU.1).mpr hyC
      exact ⟨e y,⟨hyU.2,lt_of_not_ge hneg⟩,e.left_inv hyU.1⟩
  refine ⟨U,e.isOpen_inter_preimage isOpen_ball,⟨hqe,?_⟩,?_⟩
  · change e q ∈ ball (0 : ℂ) ε
    rw [heq]
    exact mem_ball_self hε
  · rw [←hEq]
    exact (hTConv.isConnected hTNon).image _ (e.continuousOn_symm.mono hTSub)

/-- A compact original carrier with physical half-plane charts has only
finitely many genuine complementary components. -/
theorem finite_exterior_components_of_compact_halfplane_charts
    {X : Type*} [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
    (K : Set X) (hK : IsCompact K) (hNon : K.Nonempty)
    (hCharts : ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph X ℂ,
      q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im) :
    Finite (ConnectedComponents (Kᶜ : Set X)) := by
  classical
  let B := frontier K
  let Y : Set X := Kᶜ
  have hBC : IsCompact B := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  have hN (q : B) : ∃ U : Set X, IsOpen U ∧ q.val ∈ U ∧ IsConnected (U ∩ Y) := by
    obtain ⟨e,he,heq,hM⟩ := hCharts q q.property
    exact connected_exterior_neighborhood e he heq hM
  choose U hU hQU hC using hN
  have hCover : B ⊆ ⋃ q : B, U q := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hQU ⟨x,hx⟩⟩
  obtain ⟨T,hT⟩ := hBC.elim_finite_subcover U hU hCover
  let chooseY (q : B) : Y := ⟨(hC q).nonempty.choose,(hC q).nonempty.choose_spec.2⟩
  let f : ↥T → ConnectedComponents Y := fun q => chooseY q.val
  refine Finite.of_surjective f ?_
  intro c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨p,hp,hpCl⟩ := outside_component_reaches_frontier hK.isClosed hNon y
  obtain ⟨q,hqT,hpU⟩ := mem_iUnion₂.mp (hT hp)
  obtain ⟨s,hsU,hsC⟩ := _root_.mem_closure_iff.mp hpCl (U q) (hU q) hpU
  have hsY : s ∈ Y := connectedComponentIn_subset Y y.val hsC
  have hChoose : (chooseY q).val ∈ connectedComponentIn Y y.val := by
    have hD := (hC q).isPreconnected.subset_connectedComponentIn ⟨hsU,hsY⟩ inter_subset_right
      (hC q).nonempty.choose_spec
    rwa [←connectedComponentIn_eq hsC] at hD
  have hMem : chooseY q ∈ connectedComponent y := by
    rw [connectedComponentIn_eq_image y.property] at hChoose
    obtain ⟨u,hu,heu⟩ := hChoose
    exact (Subtype.ext heu) ▸ hu
  exact ⟨⟨q,hqT⟩,(ConnectedComponents.coe_eq_coe').mpr hMem⟩

/-- The original finitely-generated ambient quotient has a compact
regular carrier with only finitely many genuine exterior components. -/
theorem original_compact_subsurface_has_finite_exterior_components
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ) :
    letI := CoherentLift.lift_discrete Γ l
    letI := CoherentLift.lift_free Γ l
    ∃ K : Set (OrbitSurface l.group), IsCompact K ∧ closure (interior K) = K ∧
      IsPathConnected (OrbitSurface.projection l.group ⁻¹' interior K) ∧
      Finite (ConnectedComponents (Kᶜ : Set (OrbitSurface l.group))) ∧
      ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph (OrbitSurface l.group) ℂ,
        q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  let : PathConnectedSpace ℍ := Axial.CyclicCoordinates.planeCoordinates.symm.pathConnectedSpace
  let : PathConnectedSpace (OrbitSurface l.group) :=
    (OrbitSurface.projection_surjective l.group).pathConnectedSpace
      (OrbitSurface.continuous_projection l.group)
  obtain ⟨z,r,hr,hC,_,hReg,hPC,_,hB⟩ := original_compact_regular_subsurface Γ l hfg hnc
  let K := closedBall (OrbitSurface.projection l.group z) r
  have hNon : K.Nonempty := ⟨_,mem_closedBall_self hr.le⟩
  exact ⟨K,hC,hReg,hPC,finite_exterior_components_of_compact_halfplane_charts K hC hNon hB,hB⟩

end WP.V5.Stage1.FGCore
