import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPlateau

/-! Composition and localization of invertible holomorphic germs in a surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

open Function WP.Topology.SurfaceMarkedPointMotion
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]

omit [T2Space M] in
def Regular (f : M ≃ₜ M) (x : M) : Prop :=
  (∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z) ∧
  (∀ᶠ z in 𝓝 (f x), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f.symm z)

variable {f g : M ≃ₜ M} {x : M}
omit [T2Space M] in
theorem Regular.trans (h : Regular f x) (k : Regular g (f x)) : Regular (f.trans g) x := by
  constructor
  · filter_upwards [h.1, f.continuous.continuousAt.eventually k.1] with z hz hu
    exact hu.comp z hz
  · have ht : Tendsto g.symm (𝓝 (g (f x))) (𝓝 (f x)) := by
      simpa using g.symm.continuous.tendsto (g (f x))
    filter_upwards [k.2, ht.eventually h.2] with z hz hu
    exact hu.comp z hz

omit [T2Space M] in
theorem Regular.symm (h : Regular f x) : Regular f.symm (f x) := by
  refine ⟨h.2, ?_⟩
  rw [Homeomorph.symm_apply_apply]
  exact h.1

omit [T2Space M] in
theorem regular_fixed (h : ∀ᶠ z in 𝓝 x, f z = z) : Regular f x := by
  have h' : ∀ᶠ z in 𝓝 x, f.symm z = z := by
    filter_upwards [h] with z hz
    exact f.symm_apply_eq.mpr hz.symm
  constructor
  · filter_upwards [eventually_eventually_nhds.mpr h] with z hz
    exact contMDiffAt_id.congr_of_eventuallyEq hz
  · rw [h.self_of_nhds]
    filter_upwards [eventually_eventually_nhds.mpr h'] with z hz
    exact contMDiffAt_id.congr_of_eventuallyEq hz

def Supported (U : Set M) (f : M ≃ₜ M) : Prop :=
  ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ EqOn f id Kᶜ

variable {U : Set M}

omit [T2Space M] [ChartedSpace ℂ M] in
theorem Supported.trans (h : Supported U f) (k : Supported U g) : Supported U (f.trans g) := by
  obtain ⟨A, hA, ha, hf⟩ := h
  obtain ⟨B, hB, hb, hg⟩ := k
  refine ⟨A ∪ B, hA.union hB, union_subset ha hb, ?_⟩
  intro z hz
  exact (congrArg g (hf (fun h => hz (Or.inl h)))).trans (hg (fun h => hz (Or.inr h)))

omit [T2Space M] [ChartedSpace ℂ M] in
theorem Supported.symm (h : Supported U f) : Supported U f.symm := by
  obtain ⟨A, hA, ha, hf⟩ := h
  exact ⟨A, hA, ha, fun _ hz => f.symm_apply_eq.mpr (hf hz).symm⟩

omit [ChartedSpace ℂ M] in
theorem Supported.fix (h : Supported U f) (hx : x ∉ U) : ∀ᶠ z in 𝓝 x, f z = z := by
  obtain ⟨A, hA, ha, hf⟩ := h
  filter_upwards [hA.isClosed.isOpen_compl.eventually_mem (show x ∉ A from mt (@ha x) hx)]
    with z hz
  exact hf hz

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
