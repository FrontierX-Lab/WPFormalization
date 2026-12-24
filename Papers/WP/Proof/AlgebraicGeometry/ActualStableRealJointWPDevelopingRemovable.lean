import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalUniformization

/-! Local inverses to univalent maps and removal of finitely many exceptional points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

variable {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]

theorem regular_symm (E : M ≃ₜ N) (x : M)
    (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω E x) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω E.symm (E x) := by
  let c := chartAt ℂ x
  let d := chartAt ℂ (E x)
  let p := (c.symm.trans E.toOpenPartialHomeomorph).trans d
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have hy : E x ∈ d.source := mem_chart_source ℂ (E x)
  have hp : c x ∈ p.source := by
    refine ⟨⟨c.map_source hx, mem_univ _⟩, ?_⟩
    change E (c.symm (c x)) ∈ d.source
    rwa [c.left_inv hx]
  have hg : AnalyticAt ℂ p (c x) := by
    have hu := (contMDiffAt_iff.mp h).2
    change ContDiffWithinAt ℂ ω p (Set.range (𝓘(ℂ) : ℂ → ℂ)) (c x) at hu
    exact (hu.contDiffAt (by simp)).analyticAt
  have hn := Uniformization.deriv_ne_zero_of_injOn hg (p.open_source.mem_nhds hp) p.injOn
  let L := fderiv ℂ p (c x)
  have hs : Function.Surjective L := fun z =>
    ⟨z / deriv p (c x), (fderiv_eq_smul_deriv _).trans (div_mul_cancel₀ z hn)⟩
  have hi : Function.Injective L :=
    LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.mpr hs
  let l := (LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  have hr := p.analyticAt_symm' (i := l) hp hg rfl
  have he : p (c x) = d (E x) := congrArg (d ∘ E) (c.left_inv hx)
  rw [he] at hr
  refine contMDiffAt_iff.mpr ⟨E.symm.continuous.continuousAt, ?_⟩
  rw [E.symm_apply_apply]
  exact hr.contDiffAt.contDiffWithinAt

theorem removable_equivalence [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
    [IsManifold 𝓘(ℂ) ∞ N] (E : M ≃ₜ N) (s : Set M) (hs : s.Finite)
    (h : ∀ x ∉ s, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω E ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω E.symm := by
  have ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω E := by
    intro p
    apply removable_at p E E.continuous.continuousAt
    have hc : (s \ {p})ᶜ ∈ 𝓝 p :=
      (hs.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hc] with x hx hx'
    exact h x (fun hmem => hx' ⟨hmem, hx⟩)
  refine ⟨ha, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := E.surjective y
  exact regular_symm E x (ha x)

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
