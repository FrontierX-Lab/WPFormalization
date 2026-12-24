import Papers.WP.Proof.RandomGeometry.V5BCNative.NativePuncturedAtlas.Projection

/-! Restriction of scalars in the SAME complex charts, used only to read
actual analytic quotient charts as real smooth charts. -/
noncomputable section
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff
namespace WP.V5.Brownian.BC.QuotientLocalSmooth

lemma real_contMDiffAt_of_complex {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N] {n : ℕ∞ω} {f : M → N} {x : M}
    (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n f x) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n f x := by
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp h
  apply contMDiffAt_iff.mpr
  refine ⟨hc,?_⟩
  exact hd.restrict_scalars ℝ

end WP.V5.Brownian.BC.QuotientLocalSmooth
