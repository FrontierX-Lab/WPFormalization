import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiDual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiEnergy

/-! The Beurling transform on L² and its weak derivative characterization. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

theorem anti_dense : DenseRange anti := by
  have ht : (LinearMap.range anti).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    refine eq_bot_iff.mpr fun f hf => anti_orthogonal f (fun u =>
      ((LinearMap.range anti).mem_orthogonal' f).mp hf (anti u) ⟨u, rfl⟩)
  intro f
  change f ∈ (LinearMap.range anti).topologicalClosure
  rw [ht]
  exact Submodule.mem_top

def beurling : Plane →ₗᵢ[ℂ] Plane :=
  hol.extendOfIsometry anti_dense energy

theorem beurling_test (u : Test) : beurling (anti u) = hol u :=
  hol.extendOfIsometry_eq anti_dense energy u

theorem beurling_iff (p q : Plane) :
    p = beurling q ↔ ∀ u : Test, ⟪hol u, p⟫_ℂ = ⟪anti u, q⟫_ℂ := by
  constructor
  · rintro rfl u
    rw [← beurling_test, beurling.inner_map_map]
  intro h
  apply sub_eq_zero.mp
  apply hol_orthogonal
  intro u
  rw [inner_sub_right, h, ← beurling_test, beurling.inner_map_map, sub_self]

end WP.Analysis.PlanarRegularity.Beltrami
