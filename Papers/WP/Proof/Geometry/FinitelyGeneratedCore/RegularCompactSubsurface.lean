import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.PlaneDiskUnion
import Papers.WP.Proof.Geometry.CompactConvexSurfaceBoundaryCharts

/-! The compact original orbit patch has actual local surface boundary charts. -/

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel

private theorem open_zero_has_imaginary_points {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ p ∈ U, ∃ q ∈ U, p.im < 0 ∧ 0 < q.im := by
  obtain ⟨ε,hε,hSub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let p : ℂ := ⟨0,-(ε/2)⟩
  let q : ℂ := ⟨0,ε/2⟩
  have hp : p = -(ε/2) • Complex.I := by
    apply Complex.ext <;> simp [p,Complex.real_smul]
  have hq : q = (ε/2) • Complex.I := by
    apply Complex.ext <;> simp [q,Complex.real_smul]
  refine ⟨p,hSub ?_,q,hSub ?_,by dsimp [p]; linarith,by dsimp [q]; linarith⟩
  · rw [mem_ball,dist_zero_right,hp,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [mem_ball,dist_zero_right,hq,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith

/-- A local half-plane chart sends its zero-height center to the frontier.
The center is also in the closure of the interior on its true positive side. -/
private theorem chart_zero_mem_frontier_and_closure_interior {X : Type*} [TopologicalSpace X]
    (K : Set X) (e : OpenPartialHomeomorph X ℂ) {x : X}
    (hx : x ∈ e.source) (he : e x = 0)
    (hMem : ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im) :
    x ∈ frontier K ∧ x ∈ closure (interior K) := by
  have hxK : x ∈ K := (hMem x hx).mpr (by simp [he])
  have hxNot : x ∉ interior K := by
    intro hInt
    have hOpen := e.isOpen_image_source_inter (s := interior K) isOpen_interior
    have h0 : 0 ∈ e '' (e.source ∩ interior K) := ⟨x,⟨hx,hInt⟩,he⟩
    obtain ⟨_,⟨y,hy,rfl⟩,_,_,hp,_⟩ := open_zero_has_imaginary_points hOpen h0
    exact (not_lt_of_ge ((hMem y hy.1).mp (interior_subset hy.2))) hp
  refine ⟨⟨subset_closure hxK,hxNot⟩,?_⟩
  apply _root_.mem_closure_iff.2
  intro U hU hxU
  have hOpen := e.isOpen_image_source_inter (s := U) hU
  have h0 : 0 ∈ e '' (e.source ∩ U) := ⟨x,⟨hx,hxU⟩,he⟩
  obtain ⟨_,_,_,⟨y,hy,rfl⟩,_,hp⟩ := open_zero_has_imaginary_points hOpen h0
  let V := e.source ∩ e ⁻¹' {w : ℂ | 0 < w.im}
  have hVOpen : IsOpen V :=
    e.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im)
  have hVSub : V ⊆ K := fun w hw => (hMem w hw.1).mpr hw.2.le
  exact ⟨y,hy.2,interior_maximal hVSub hVOpen ⟨hy.1,hp⟩⟩

/-- Convert the physical plane chart to a same-quotient open chart on an
injective projection sheet. -/
private theorem extend_plane_chart_to_orbit
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (x : ℍ) (K : Set (OrbitSurface D)) (V : Set ℍ) (hV : IsOpen V) (hxV : x ∈ V)
    (H : ℂ ≃ₜ ℂ) (hx0 : H (x : ℂ) = 0)
    (hModel : ∀ y ∈ V, OrbitSurface.projection D y ∈ K ↔ 0 ≤ (H (y : ℂ)).im) :
    ∃ e : OpenPartialHomeomorph (OrbitSurface D) ℂ,
      OrbitSurface.projection D x ∈ e.source ∧ e (OrbitSurface.projection D x) = 0 ∧
      ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im := by
  obtain ⟨ε,hε,hIso⟩ := OrbitSurface.exists_ball_projection_isometry D x
  let Ω := V ∩ ball x ε
  have hΩ : IsOpen Ω := hV.inter isOpen_ball
  have hxΩ : x ∈ Ω := ⟨hxV,mem_ball_self hε⟩
  let π := OrbitSurface.projection D
  have hInj : InjOn π Ω := by
    intro a ha b hb h
    let a' : ball x ε := ⟨a,ha.2⟩
    let b' : ball x ε := ⟨b,hb.2⟩
    exact congrArg Subtype.val (hIso.injective (show π a' = π b' from h))
  let p := OpenPartialHomeomorph.ofContinuousOpen (hInj.toPartialEquiv π Ω)
    (OrbitSurface.continuous_projection D).continuousOn
    (OrbitSurface.isOpenQuotientMap_projection D).isOpenMap hΩ
  let c := UpperHalfPlane.ofComplex.symm.restrOpen Ω hΩ
  have hS : p.source = c.source := (univ_inter Ω).symm
  let e₀ := p.symm.trans' c hS
  let e := e₀.trans H.toOpenPartialHomeomorph
  have heS : e.source = π '' Ω := by
    rw [show e.source = (e₀.trans H.toOpenPartialHomeomorph).source from rfl,
      OpenPartialHomeomorph.trans_source]
    change p.target ∩ (e₀ ⁻¹' univ) = π '' Ω
    rw [preimage_univ,inter_univ]
    rfl
  have hE (y : ℍ) (hy : y ∈ Ω) : e (π y) = H (y : ℂ) := by
    change H ((p.symm (p y) : ℍ) : ℂ) = H (y : ℂ)
    rw [p.left_inv (show y ∈ p.source from hy)]
  refine ⟨e,by rw [heS]; exact ⟨x,hxΩ,rfl⟩, (hE x hxΩ).trans hx0,?_⟩
  intro y hy
  rw [heS] at hy
  obtain ⟨w,hw,rfl⟩ := hy
  rw [hE w hw]
  exact hModel w hw.1

/-- A compact exact metric patch of the original quotient is a regular
closed subsurface. Its actual boundary is the cutoff sphere and has
literal local half-plane charts. The interior lift is path connected. -/
theorem original_compact_regular_subsurface
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ) :
    letI := CoherentLift.lift_discrete Γ l
    letI := CoherentLift.lift_free Γ l
    ∃ (z : ℍ) (r : ℝ), 0 < r ∧
      let K := closedBall (OrbitSurface.projection l.group z) r
      IsCompact K ∧
      interior K = ball (OrbitSurface.projection l.group z) r ∧
      closure (interior K) = K ∧
      IsPathConnected (OrbitSurface.projection l.group ⁻¹' interior K) ∧
      frontier K = sphere (OrbitSurface.projection l.group z) r ∧
      ∀ q ∈ frontier K,
        ∃ e : OpenPartialHomeomorph (OrbitSurface l.group) ℂ,
          q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  obtain ⟨z,r,hr,hK,hPC,hReg⟩ := original_regular_orbitBall_carrier Γ l hfg hnc
  let π := OrbitSurface.projection l.group
  let K := closedBall (π z) r
  have hCharts (q : OrbitSurface l.group) (hq : dist q (π z) = r) :
      ∃ e : OpenPartialHomeomorph (OrbitSurface l.group) ℂ,
        q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im := by
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective l.group q
    obtain ⟨F,V,hV,hxV,hFN,hCard,hContact,hPair,hModel⟩ := hReg x hq
    let c (g : l.group) := poincareDiskCenter (g • z) r
    let R (g : l.group) := (g • z).im * Real.sinh r
    have hDisk (g : l.group) (hg : g ∈ F) : dist (x : ℂ) (c g) = R g := by
      apply le_antisymm
      · exact (mem_poincareClosedDisk_iff (g • z) x hr.le).mpr (hContact g hg).le
      · apply le_of_not_gt
        intro h
        exact (not_lt_of_ge (hContact g hg).ge)
          ((mem_poincareOpenDisk_iff (g • z) x hr.le).mp h)
    obtain ⟨t,ht⟩ := regular_frontier_contacts_have_common_interior F hFN hCard
      (fun g => g • z) x r hr hContact hPair
    obtain ⟨W,H,hW,hxW,hxH,hHalf⟩ := disk_union_has_halfplane_chart F hFN c R x t hDisk ht
    let N := V ∩ ((↑) : ℍ → ℂ) ⁻¹' W
    have hN : IsOpen N := hV.inter (hW.preimage UpperHalfPlane.continuous_coe)
    refine extend_plane_chart_to_orbit l.group x K N hN ⟨hxV,hxW⟩ H hxH fun y hy => ?_
    exact (hModel y hy.1).trans <| (exists_congr fun g =>
      and_congr_right fun _ => (mem_poincareClosedDisk_iff (g • z) y hr.le).symm).trans
      (hHalf y hy.2)
  have hS (q : OrbitSurface l.group) (hq : q ∈ sphere (π z) r) :
      q ∈ frontier K ∧ q ∈ closure (interior K) := by
    obtain ⟨e,heA,heB,heC⟩ := hCharts q hq
    exact chart_zero_mem_frontier_and_closure_interior K e heA heB heC
  have hInt : interior K = ball (π z) r := by
    apply le_antisymm _ (interior_maximal ball_subset_closedBall isOpen_ball)
    intro q hq
    have hqK : q ∈ K := interior_subset hq
    apply lt_of_le_of_ne (show dist q (π z) ≤ r from hqK)
    intro he
    exact (hS q he).1.2 hq
  have hClosed : closure (interior K) = K := by
    apply le_antisymm (closure_minimal interior_subset isClosed_closedBall) _
    intro q hq
    rcases lt_or_eq_of_le (show dist q (π z) ≤ r from hq) with hlt | he
    · exact subset_closure (hInt.symm ▸ hlt)
    · exact (hS q he).2
  have hBound : frontier K = sphere (π z) r := by
    rw [isClosed_closedBall.frontier_eq,hInt]
    exact closedBall_sdiff_ball
  refine ⟨z,r,hr,hK,hInt,hClosed,by rw [hInt]; exact hPC,hBound,?_⟩
  intro q hq
  have hqS : q ∈ sphere (π z) r := hBound ▸ hq
  exact hCharts q hqS

end WP.V5.Stage1.FGCore
