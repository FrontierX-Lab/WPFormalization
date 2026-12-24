import Papers.WP.Proof.Geometry.SimpleSmallWaist.OneEdgeKernel
import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.MeanBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.Stage1.SmallWaist
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.PositivePlanar.Weighted
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- Actual nonseparating curve catalog, with every nonnegative Borel
weight, all cusp counts and the genuine physical length Jacobian. -/
theorem nonseparating_weighted_nn_upper :
    ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,∀L : ℝ,L≤1 →
      ∀f : ℝ→ℝ≥0∞,Measurable f →
      (∫⁻X : G.Moduli g n (fun _ => 0),
        WP.V5.Stage1.NonseparatingMean.curveSum T X L f ∂wpProbability G g n)≤
        ENNReal.ofReal (2*Real.exp 1)*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
  obtain ⟨N,hN⟩ := primitive_nonseparating_volume_ratio_bound P
  refine ⟨max 3 N,?_⟩
  intro g hg n L hL f hf
  have hg3 : 3≤g := (le_max_left _ _).trans hg
  obtain ⟨hV,hR⟩ := hN g ((le_max_right _ _).trans hg) n
  have hchild : 0≤volumeModel P (g-1) (n+2) :=
    (diagonal_volume_pos_nonempty P (g-1) (n+2) (by omega) (by unfold Stable;omega)).le
  have horbit (o : NonseparatingOrbit T g n) :
      (∫⁻X : G.Moduli g n (fun _ => 0),T.orbitSum o.val (lengthTest L f) X
        ∂wpProbability G g n)≤
        ENNReal.ofReal (2*Real.exp 1)*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
    have hi := actual_one_edge_mean_upper T MI hg3 hV o.val L
      (Real.exp 1*volumeModel P (g-1) (n+2)) f hf (by
        intro t ht
        apply (OneEdgeCut.nonseparating_volume_upper (T.cut o.val) G (by omega) o.property
          (T.cut_euler o.val) (fun _ => t) (fun _ => ht.1)).trans
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ht.2.trans hL)) hchild)
    apply hi.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Real.exp 1*(volumeModel P (g-1) (n+2)/volumeModel P g n) := by ring
      _ ≤ Real.exp 1*2 := mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  simp_rw [WP.V5.Stage1.NonseparatingMean.curveSum_eq_orbitSum T]
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val _ (lengthTest_measurable L f hf))]
  calc
    _ ≤ ∑_o : NonseparatingOrbit T g n,
        ENNReal.ofReal (2*Real.exp 1)*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) :=
      Finset.sum_le_sum (fun o _ => horbit o)
    _ = (Fintype.card (NonseparatingOrbit T g n) : ℝ≥0∞)*
        (ENNReal.ofReal (2*Real.exp 1)*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t)) := by simp
    _ ≤ 1*(ENNReal.ofReal (2*Real.exp 1)*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t)) := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast primitiveNonseparatingOrbit_card_le_one T g n
    _ = _ := one_mul _

include MI in
/-- The complete actual two-positive-genus separating catalog, with all
labelled cusp allocations and the original inverse-genus rate. -/
theorem positive_genus_weighted_nn_upper :
    ∃K : ℝ,0<K ∧ ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,∀L : ℝ,L≤1 →
      ∀f : ℝ→ℝ≥0∞,Measurable f →
      (∫⁻X : G.Moduli g n (fun _ => 0),
        WP.V5.Stage1.PositiveSeparatingMean.curveSum T X L f ∂wpProbability G g n)≤
        ENNReal.ofReal (Real.exp 1*K/(g : ℝ))*(∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
  obtain ⟨K,hK,N,hN⟩ := primitive_separating_volume_sum_uniform P
  obtain ⟨M,hM⟩ := primitive_nonseparating_volume_ratio_bound P
  refine ⟨K,hK,max 3 (max N M),?_⟩
  intro g hg n L hL f hf
  have hg3 : 3≤g := (le_max_left _ _).trans hg
  have hgN : N≤g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hgM : M≤g := (le_max_right _ _).trans ((le_max_right _ _).trans hg)
  have hV := (hM g hgM n).1
  have horbit (o : PrimitiveSeparatingOrbit T g n) :
      (∫⁻X : G.Moduli g n (fun _ => 0),T.orbitSum o.val (lengthTest L f) X
        ∂wpProbability G g n)≤
        ENNReal.ofReal (Real.exp 1*primitiveSeparatingOrbitWeight T o/volumeModel P g n)*
          (∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
    apply actual_one_edge_mean_upper T MI hg3 hV o.val L
      (Real.exp 1*primitiveSeparatingOrbitWeight T o) f hf
    intro t ht
    apply (primitiveSeparatingOrbit_volume_upper T o (fun _ => t) (fun _ => ht.1)).trans
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ht.2.trans hL))
      (primitiveSeparatingOrbitWeight_nonneg T o)
  simp_rw [WP.V5.Stage1.PositiveSeparatingMean.curveSum_eq_orbitSum T]
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val _ (lengthTest_measurable L f hf))]
  calc
    _ ≤ ∑o : PrimitiveSeparatingOrbit T g n,
        ENNReal.ofReal (Real.exp 1*primitiveSeparatingOrbitWeight T o/volumeModel P g n)*
          (∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := Finset.sum_le_sum (fun o _ => horbit o)
    _ = ENNReal.ofReal (Real.exp 1*(∑o : PrimitiveSeparatingOrbit T g n,
        primitiveSeparatingOrbitWeight T o)/volumeModel P g n)*
          (∫⁻t in Icc 0 L,f t*ENNReal.ofReal t) := by
      rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg]
      · congr 2
        rw [Finset.mul_sum,Finset.sum_div]
      · intro o _
        exact div_nonneg (mul_nonneg (Real.exp_pos _).le (primitiveSeparatingOrbitWeight_nonneg T o)) hV.le
    _ ≤ _ := by
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      have hsum := primitiveSeparatingOrbit_weight_ratio_sum_le T (g:=g) (n:=n) hV
      change (∑o : PrimitiveSeparatingOrbit T g n,primitiveSeparatingOrbitWeight T o)/volumeModel P g n≤_ at hsum
      calc
        _ = Real.exp 1*((∑o : PrimitiveSeparatingOrbit T g n,
            primitiveSeparatingOrbitWeight T o)/volumeModel P g n) := by ring
        _ ≤ Real.exp 1*(K/(g : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum.trans (hN g hgN n)) (Real.exp_pos _).le
        _ = _ := by ring

end WP.V5.Stage1.SmallWaist
