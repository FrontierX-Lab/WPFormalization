import Papers.WP.Proof.Topology.Clutching.ComplexDiskFixedPoint
import Papers.WP.Proof.Topology.PlanarJordan
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Convex.Topology

/-! A local homeomorphism preserving a Jordan boundary fixes a point in
the bounded disk, using planar Schönflies and the boundary winding. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped Topology

namespace WP.Topology.PlanarJordan

/-- Under a local homeomorphism in the interior, the maximum of the norm
on the closed unit disk is attained on its actual boundary. -/
private theorem exists_disk_norm_maximum_on_boundary {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hLocal : IsLocalHomeomorphOn F (ball (0 : ℂ) 1)) :
    ∃ x ∈ sphere (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1, ‖F y‖ ≤ ‖F x‖ := by
  have hNonempty : (closedBall (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨x, hx, hMax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn hNonempty hF.norm
  have hx₀ : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
  refine ⟨x, ?_, hMax⟩
  rw [mem_sphere, dist_zero_right]
  by_contra hNot
  have hxInt : x ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]
    exact lt_of_le_of_ne hx₀ hNot
  obtain ⟨g, hxg, hEq⟩ := hLocal x hxInt
  let U := ball (0 : ℂ) 1 ∩ g.source
  have hU : IsOpen U := isOpen_ball.inter g.open_source
  have hImage : IsOpen (F '' U) := by
    rw [hEq]
    exact g.isOpen_image_of_subset_source hU inter_subset_right
  have hxImage : F x ∈ F '' U := ⟨x, ⟨hxInt, hxg⟩, rfl⟩
  have hSmall : F '' U ⊆ closedBall (0 : ℂ) ‖F x‖ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hMax (ball_subset_closedBall hy.1)
  have hNear : closedBall (0 : ℂ) ‖F x‖ ∈ 𝓝 (F x) :=
    Filter.mem_of_superset (hImage.mem_nhds hxImage) hSmall
  have hInner : F x ∈ interior (closedBall (0 : ℂ) ‖F x‖) := mem_interior_iff_mem_nhds.mpr hNear
  rw [interior_closedBall', mem_ball, dist_zero_right] at hInner
  exact lt_irrefl _ hInner

/-- A simple circle inside a centered open disk forces a fixed point for
a local homeomorphism on that disk which maps the circle to itself. -/
theorem exists_fixedPoint_of_preserves_jordan_curve
    (c : C(sphere (0 : ℂ) 1, ℂ)) (hc : Injective c)
    {R : ℝ} (hR : ∀ z, ‖c z‖ < R) {T : ℂ → ℂ}
    (hT : IsLocalHomeomorphOn T (ball (0 : ℂ) R))
    (hCircle : MapsTo T (range c) (range c)) :
    ∃ x ∈ ball (0 : ℂ) R, T x = x := by
  obtain ⟨J, hJ⟩ := extend_circle c hc
  have hJLoc : IsLocalHomeomorphOn J (ball (0 : ℂ) 1) := fun x _ => J.isLocalHomeomorph x
  obtain ⟨z, hz, hMaxJ⟩ := exists_disk_norm_maximum_on_boundary J.continuous.continuousOn hJLoc
  have hDom : MapsTo J (closedBall (0 : ℂ) 1) (ball (0 : ℂ) R) := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    exact (hMaxJ x hx).trans_lt (by simpa only [hJ ⟨z, hz⟩] using hR ⟨z, hz⟩)
  let F := J.symm ∘ T ∘ J
  have hFT : IsLocalHomeomorphOn (T ∘ J) (ball (0 : ℂ) 1) :=
    hT.comp hJLoc (fun _ hx => hDom (ball_subset_closedBall hx))
  have hF : IsLocalHomeomorphOn F (ball (0 : ℂ) 1) :=
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp J.symm.isLocalHomeomorph).comp hFT
      (fun _ _ => mem_univ _)
  have hFC : ContinuousOn F (closedBall (0 : ℂ) 1) :=
    J.symm.continuous.comp_continuousOn (hT.continuousOn.comp J.continuous.continuousOn hDom)
  have hCircleF (x : ℂ) (hx : x ∈ sphere (0 : ℂ) 1) : ‖F x‖ = 1 := by
    have hX : J x ∈ range c := ⟨⟨x, hx⟩, (hJ ⟨x, hx⟩).symm⟩
    obtain ⟨y, hy⟩ := hCircle hX
    have hEq : F x = (y : ℂ) := by
      change J.symm (T (J x)) = y
      rw [← hy, ← hJ y, J.symm_apply_apply]
    simpa only [hEq, mem_sphere, dist_zero_right] using y.2
  obtain ⟨y, hy, hMaxF⟩ := exists_disk_norm_maximum_on_boundary hFC hF
  have hFD (x : WP.CircleLift.ClosedDisk) : ‖F x‖ ≤ 1 :=
    (hMaxF x (by simpa only [mem_closedBall, dist_zero_right] using x.2)).trans (hCircleF y hy).le
  let f : C(WP.CircleLift.ClosedDisk, WP.CircleLift.ClosedDisk) :=
    ⟨fun x => ⟨F x, hFD x⟩, by
      apply Continuous.subtype_mk
      exact hFC.comp_continuous continuous_subtype_val fun x =>
        by simpa only [mem_closedBall, dist_zero_right] using x.2⟩
  obtain ⟨x, hx⟩ := WP.CircleLift.exists_complex_disk_fixedPoint f
  have hX : (x : ℂ) ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using x.2
  have hFix : F x = (x : ℂ) := congrArg Subtype.val hx
  refine ⟨J x, hDom hX, ?_⟩
  rw [← J.apply_symm_apply (T (J x))]
  exact congrArg J hFix


/-- A sheet map over a common local homeomorphism, preserving a Jordan
boundary in the disk, is the identity there. -/
theorem eqOn_id_of_shared_projection_of_preserves_jordan_curve
    {Y : Type*} [TopologicalSpace Y] {E : ℂ → Y} {U : Set ℂ}
    (hU : IsOpen U) (hE : IsLocalHomeomorphOn E U)
    (c : C(sphere (0 : ℂ) 1, ℂ)) (hc : Injective c)
    {R : ℝ} (hR : ∀ z, ‖c z‖ < R) {T : ℂ → ℂ}
    (hT : ContinuousOn T (ball (0 : ℂ) R))
    (hB : ball (0 : ℂ) R ⊆ U) (hTU : MapsTo T (ball (0 : ℂ) R) U)
    (hProj : EqOn (E ∘ T) E (ball (0 : ℂ) R))
    (hCircle : MapsTo T (range c) (range c)) :
    EqOn T id (ball (0 : ℂ) R) := by
  let B := ball (0 : ℂ) R
  have hET : IsLocalHomeomorphOn (E ∘ T) B :=
    IsLocalHomeomorphOn.mk (E ∘ T) B fun x hx => by
      obtain ⟨e, he, heq⟩ := hE x (hB hx)
      let g := e.restrOpen B isOpen_ball
      refine ⟨g, ⟨he, hx⟩, ?_⟩
      intro y hy
      exact (hProj (show y ∈ e.source ∩ B from hy).2).trans (congrFun heq y)
  have hLoc : IsLocalHomeomorphOn T B := hET.of_comp_left (hE.mono (image_subset_iff.mpr hTU))
    (fun x hx => hT.continuousAt (isOpen_ball.mem_nhds hx))
  obtain ⟨q, hq, hqEq⟩ := exists_fixedPoint_of_preserves_jordan_curve c hc hR hLoc hCircle
  let _ : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
  let P (u : U) := E u
  have hP : IsLocalHomeomorph P := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (hE.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun u _ => u.2))
  let f (x : B) : U := ⟨T x, hTU x.2⟩
  let g (x : B) : U := ⟨x, hB x.2⟩
  have hf : Continuous f :=
    ((continuousOn_iff_continuous_domRestrict.mp hT)).subtype_mk fun x => hTU x.2
  have hg : Continuous g := continuous_subtype_val.subtype_mk fun x => hB x.2
  have hSame : P ∘ f = P ∘ g := funext fun x => hProj x.2
  let x₀ : B := ⟨q, hq⟩
  have hAt : f x₀ = g x₀ := Subtype.ext hqEq
  have heq := (T2Space.isSeparatedMap P).eq_of_comp_eq hP.isLocallyInjective hf hg hSame x₀ hAt
  intro x hx
  exact congrArg (fun a : B → U => (a ⟨x, hx⟩ : ℂ)) heq

end WP.Topology.PlanarJordan
