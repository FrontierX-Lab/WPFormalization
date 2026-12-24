import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAffine

/-! Regular functions are constant on every compact analytic component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface
variable [Smooth C.prestable.projection]
variable {hr C}

theorem component_open (p : Surface hr C) : IsOpen (connectedComponent p) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨D, hd⟩ := covered hr C x
  let e := diskChart hr C D
  have ht : e x ∈ ball (0 : ℂ) D.r := e.map_source hd
  have hc : _root_.IsPreconnected (e.symm '' ball (0 : ℂ) D.r) :=
    (convex_ball (0 : ℂ) D.r).isPreconnected.image _ e.symm.continuousOn
  rw [connectedComponent_eq hx]
  apply Filter.mem_of_superset _ (hc.subset_connectedComponent ⟨e x, ht, e.left_inv hd⟩)
  rw [← e.left_inv hd]
  exact e.symm.image_mem_nhds ht (isOpen_ball.mem_nhds ht)

open Classical in
def readSection {U : C.prestable.curve.Opens} (t : Γ(C.prestable.curve, U))
    (x : Surface hr C) : ℂ :=
  if h : ⊤ ≤ x.point ⁻¹ᵁ U then actualMarkedOpenEvaluation x.point U h t else 0

theorem section_analytic {U : C.prestable.curve.Opens} (t : Γ(C.prestable.curve, U))
    (D : Disk C.prestable.projection) {x : Surface hr C} (h : D.inner x.point)
    (hu : ⊤ ≤ x.point ⁻¹ᵁ U) :
    AnalyticAt ℂ (readSection t ∘ (diskChart hr C D).symm) (diskChart hr C D x) := by
  obtain ⟨hz, hzx⟩ := coordinate_spec hr D h
  have ht : ⊤ ≤ D.point (coordinate hr D x) ⁻¹ᵁ U := by rwa [hzx]
  apply (D.analytic_readOn t (ball_subset_closedBall hz) ht).congr
  filter_upwards [isOpen_ball.eventually_mem hz] with z hw
  change D.readOn t z = readSection t (parametrization hr D z)
  classical
  exact congrArg (fun a : Point C.prestable.curve =>
    if h : ⊤ ≤ a ⁻¹ᵁ U then actualMarkedOpenEvaluation a U h t else 0) (param_point hr D hw).symm

theorem section_constant {U : C.prestable.curve.Opens} (t : Γ(C.prestable.curve, U))
    (p : Surface hr C) (h : ∀ x ∈ connectedComponent p, ⊤ ≤ x.point ⁻¹ᵁ U) :
    ∀ x ∈ connectedComponent p, readSection t x = readSection t p := by
  let f : Surface hr C → ℂ := readSection t
  let A := connectedComponent p
  have ho := component_open p
  have hc : IsClosed A := isClosed_connectedComponent
  have hf : ContinuousOn f A := by
    intro x hx
    obtain ⟨D, hd⟩ := covered hr C x
    exact ((diskChart hr C D).symm.continuousAt_iff_continuousAt_comp_right hd
      |>.mpr (section_analytic t D hd (h x hx)).continuousAt).continuousWithinAt
  obtain ⟨x, hx, hM⟩ := hc.isCompact.exists_isMaxOn ⟨p, mem_connectedComponent⟩ hf.norm
  let B := {y | y ∈ A ∧ f y = f x}
  have hB : IsClopen B := by
    refine ⟨hc.isClosed_eq hf continuousOn_const, isOpen_iff_mem_nhds.mpr ?_⟩
    rintro y ⟨hy, he⟩
    obtain ⟨D, hd⟩ := covered hr C y
    let e := diskChart hr C D
    have ha := section_analytic t D hd (h y hy)
    have hm : IsLocalMax (norm ∘ (f ∘ e.symm)) (e y) := by
      have ht := e.symm.continuousAt (e.map_source hd)
      rw [ContinuousAt, e.left_inv hd] at ht
      filter_upwards [ht.eventually (ho.eventually_mem hy)] with z hz
      change ‖f (e.symm z)‖ ≤ ‖f (e.symm (e y))‖
      rw [e.left_inv hd, he]
      exact hM hz
    have hj := Complex.eventually_eq_of_isLocalMax_norm
      (ha.eventually_analyticAt.mono fun _ hv => hv.differentiableAt) hm
    filter_upwards [ho.eventually_mem hy, e.open_source.eventually_mem hd,
      (e.continuousAt hd).eventually hj] with z hz hz' heq
    refine ⟨hz, ?_⟩
    change f (e.symm (e z)) = f (e.symm (e y)) at heq
    rwa [e.left_inv hz', e.left_inv hd, he] at heq
  have he : A ⊆ B :=
    isConnected_connectedComponent.isPreconnected.subset_isClopen hB ⟨x, hx, hx, rfl⟩
  exact fun y hy => (he hy).2.trans (he mem_connectedComponent).2.symm

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
