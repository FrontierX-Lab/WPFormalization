import Papers.WP.Proof.Geometry.SimplePairMoments.DisjointCatalog

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SimplePairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include MI in
/-- Exact ACTUAL disjoint-simple-pair MI for all physical cutoffs and
Borel nonnegative weights. The original two edge labels, cut volume,
orbifold coefficient and the TWO length Jacobian factors are retained. -/
theorem disjointPair_wp_lintegral (hg : 3≤g) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻X : G.Moduli g n (fun _ => 0),selectedSum H X L (Disjoint H T) F
      ∂G.wpMeasure g n (fun _ => 0))=
      ∑o : T.Orbit g n 2,T.coefficient o*
        ∫⁻x : Fin 2→ℝ in {x | ∀i,0≤x i},
          pairLengthTest L F x*ENNReal.ofReal ((T.cut o).volumeProduct G x)*
            ∏i,ENNReal.ofReal (x i) := by
  simp_rw [disjointSum_eq_orbitSum H T]
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o _ (pairLengthTest_measurable L F hF))]
  apply Finset.sum_congr rfl
  intro o _
  exact MI.orbit_integral o (by unfold Stable;omega)
    (by intro he;cases Prod.mk.inj he;omega) (by intro he;cases Prod.mk.inj he;omega)
    _ (pairLengthTest_measurable L F hF)

include MI in
/-- Literal normalized WP disjoint-pair mean. No positivity, statistical
moment, leading graph or remainder estimate is inserted as a premise. -/
theorem disjointPair_probability_lintegral (hg : 3≤g) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻X : G.Moduli g n (fun _ => 0),selectedSum H X L (Disjoint H T) F
      ∂wpProbability G g n)=
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹*
        ∑o : T.Orbit g n 2,T.coefficient o*
          ∫⁻x : Fin 2→ℝ in {x | ∀i,0≤x i},
            pairLengthTest L F x*ENNReal.ofReal ((T.cut o).volumeProduct G x)*
              ∏i,ENNReal.ofReal (x i) := by
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,disjointPair_wp_lintegral H T MI hg L F hF]

end WP.V5.Stage1.SimplePairs
