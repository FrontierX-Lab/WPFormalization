import Papers.WP.Proof.Local.RootedCutCover.WeightedCover
import Papers.WP.Proof.Combinatorics.ProfileCover.OrbitCover

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
universe u v w z
namespace WP.V5.Stage1.RootedOrbitLinear
open WP.External WP.Critical WP.V5.Stage1.CarrierCount
open WP.V5.Stage1.RootedCutCover WP.V5.Stage1.ProfileCover
open scoped Classical ENNReal BigOperators
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r M : ℕ}
local instance sourceOrbitFintype {q : ℕ} (S : CutSkeleton r q) :
    Fintype (CutGraphOrbits.Orbits T S (g:=g) (n:=n)) := by
  classical
  unfold CutGraphOrbits.Orbits
  infer_instance

/-- Exact singleton-root source filter, preserving ALL exterior allocations. -/
theorem template_weight_eq_source_filter
    (t : {t : RootTemplate r M // t.Valid}) (v : T.Orbit g n r → ℝ≥0∞) :
    (∑'o : CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n),
      templateWeight T t v o) =
      ∑o∈rootFixedOrbits T (g:=g) (n:=n) t.val.skeleton Finset.univ {t.val.root}
        t.val.genera t.val.cuspCounts,v o.val := by
  classical
  rw [tsum_fintype]
  unfold rootFixedOrbits
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro o _ho
  simp only [templateWeight,Finset.mem_singleton,forall_eq,RootTemplate.genera_root,
    RootTemplate.cuspCounts_root]

/-- The complete original real WP-volume sum and its literal normalized
NN weight are the SAME kernel, rather than a model replacement. -/
theorem template_normalized_weight_eq_source
    (t : {t : RootTemplate r M // t.Valid}) (x : Fin r → ℝ) :
    (∑'o : CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n),
      templateWeight T t
        (fun o => ENNReal.ofReal ((T.cut o).volumeProduct G x/cuspVolume G g n)) o) =
      ENNReal.ofReal ((∑o∈rootFixedOrbits T (g:=g) (n:=n) t.val.skeleton Finset.univ {t.val.root}
        t.val.genera t.val.cuspCounts,(T.cut o.val).volumeProduct G x)/cuspVolume G g n) := by
  rw [template_weight_eq_source_filter]
  have hp (o : CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n)) :
      0≤(T.cut o.val).volumeProduct G x/cuspVolume G g n := by
    apply div_nonneg _ ENNReal.toReal_nonneg
    unfold MulticurveCutData.volumeProduct
    exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  rw [Finset.sum_div,ENNReal.ofReal_sum_of_nonneg (fun o _ => hp o)]

end WP.V5.Stage1.RootedOrbitLinear
