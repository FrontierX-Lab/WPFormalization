import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTorusComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! The measured cusp limit at every labelled nonnegative boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

open Filter
open scoped _root_.Topology

theorem cusps : CuspLimit := by
  intro g n _ hs L hL _
  apply tendsto_iff_seq_tendsto.mpr
  intro t ht
  let u := fun k => if 0 < t k then t k else 1
  have hp (k : ℕ) : 0 < u k := by
    unfold u
    split
    · assumption
    · exact one_pos
  have he : t =ᶠ[atTop] u := by
    filter_upwards [ht.eventually self_mem_nhdsWithin] with k hk
    exact (ite_eq_left (show 0 < t k from hk)).symm
  have hu := (ht.mono_right nhdsWithin_le_nhds).congr' he
  have hw : Tendsto (fun k => outward L (u k)) atTop (𝓝 L) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [outward,add_zero] using (tendsto_const_nhds (x := L i)).add hu
  refine (Physical.Face.volume_tendsto hs hL
    (fun k i => add_pos_of_nonneg_of_pos (hL i) (hp k)) hw).congr' ?_
  filter_upwards [he] with k hk
  simp only [Function.comp_apply]
  rw [hk]
  rfl

theorem full_iff :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      Law paired ∧ ClosedPairing := by
  rw [full_iff_recursion,and_iff_right cusps]

theorem torus_all (L : Fin 1 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure 1 1 L Set.univ).toReal =
      (L 0 ^ 2 + 4 * Real.pi ^ 2) / 48 := by
  exact Physical.Face.volume_extend (by decide) hL
    (fun V => (V 0 ^ 2 + 4 * Real.pi ^ 2) / 48) (by fun_prop) Fixed.Trinion.Single.volume

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
