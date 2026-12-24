import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.ChainMetric
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Holonomy
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! The canonical projection respects every original zero-cost seam and
is nonexpanding for the original chain distance. -/
noncomputable section
open Set
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot DecorationPath CanonicalGraftAtlas GraftRealizationProposal RootForestGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.NativeQuotient

def canonicalGraftGroup (g : GraftedData) : SurfaceGroup :=
  actualGraftGroup (canonicalGraftAtlas g) (canonicalGraftHolonomyRegularity g)

private theorem leafTranslation_side (s : ℝ) :
    leafTranslation • sidePoint 2 (-s) = sidePoint 1 s := by
  apply UpperHalfPlane.ext
  rw [leafTranslation,WP.V5.Local.Representation.mk_smul,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [leafTranslationSL,sidePoint, Complex.ext_iff]

def graftOrbitRaw (g : GraftedData) (x : GraftRawPoint g) :
    OrbitSurface (canonicalGraftGroup g) :=
  projection _ ((canonicalGraftAtlas g).chart x.1 • x.2.val)

private theorem graftOrbitRaw_fold (g : GraftedData) (v : GraftVertex g)
    (hv : graftLeaf g v) (s : ℝ) :
    graftOrbitRaw g (v,triangleSide 1 s) = graftOrbitRaw g (v,triangleSide 2 (-s)) := by
  let A := (canonicalGraftAtlas g).chart v
  let a : Deck (canonicalGraftGroup g) := ⟨graftFoldGenerator (canonicalGraftAtlas g) v,
    Subgroup.subset_closure ⟨v,hv,rfl⟩⟩
  have ha : a • (A • sidePoint 2 (-s)) = A • sidePoint 1 s := by
    change (A*leafTranslation*A⁻¹) • (A • sidePoint 2 (-s)) = _
    rw [mul_smul,inv_smul_smul,mul_smul,leafTranslation_side]
  change projection _ (A • sidePoint 1 s) = projection _ (A • sidePoint 2 (-s))
  rw [←ha,projection_smul]

theorem graftOrbitRaw_glue (g : GraftedData) (x y : GraftRawPoint g)
    (h : graftedGluePair g x y ∨ graftedGluePair g y x) :
    graftOrbitRaw g x = graftOrbitRaw g y := by
  rcases (symmetric_graft_glue_iff g x y).mp h with ht | hf | hf
  · obtain ⟨v,w,j,k,s,hp,rfl,rfl⟩ := ht
    exact congrArg (projection _) ((canonicalGraftAtlas g).edge_match v w j k s hp)
  · obtain ⟨v,s,hv,rfl,rfl⟩ := hf
    exact graftOrbitRaw_fold g v hv s
  · obtain ⟨v,s,hv,rfl,rfl⟩ := hf
    exact (graftOrbitRaw_fold g v hv s).symm

private abbrev graftOrbitMetric (g : GraftedData) :
    MetricSpace (OrbitSurface (canonicalGraftGroup g)) :=
  metricSpaceFromSpecification _ (quotientGeometrySpecification _)

private theorem graftOrbitRaw_edist_le_link (g : GraftedData) (x y : GraftRawPoint g) :
    let := graftOrbitMetric g
    edist (graftOrbitRaw g x) (graftOrbitRaw g y) ≤ graftedLinkCost g x y := by
  let := graftOrbitMetric g
  change edist (graftOrbitRaw g x) (graftOrbitRaw g y) ≤ graftedLinkCost g x y
  classical
  by_cases hg : graftedGluePair g x y ∨ graftedGluePair g y x
  · rw [graftOrbitRaw_glue g x y hg,edist_self]
    exact bot_le
  · by_cases hv : x.1 = y.1
    · rw [graftedLinkCost,ite_eq_right hg,ite_eq_left hv,edist_dist,edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [installed_dist_eq _ (quotientGeometrySpecification _)]
      simp only [graftOrbitRaw,quotientDistance_projection,orbitDistance,←hv]
      exact (Metric.infDist_le_dist_of_mem (MulAction.mem_orbit_self _)).trans_eq
        ((isometry_smul ℍ ((canonicalGraftAtlas g).chart x.1)).dist_eq _ _)
    · rw [graftedLinkCost,ite_eq_right hg,ite_eq_right hv]
      exact le_top

private theorem edist_le_sum {α : Type*} [PseudoEMetricSpace α] {n : ℕ}
    (p : Fin (n + 1) → α) :
    edist (p 0) (p (Fin.last n)) ≤ ∑ i : Fin n, edist (p i.castSucc) (p i.succ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => p i.castSucc)
    exact (edist_triangle (p 0) (p (Fin.last n).castSucc) (p (Fin.last (n + 1)))).trans
      (add_le_add (by simpa only [Fin.castSucc_zero,Fin.succ_castSucc] using h) le_rfl)

private theorem graftOrbitRaw_edist_le_sum (g : GraftedData) (n : ℕ)
    (p : Fin (n + 1) → GraftRawPoint g) :
    let := graftOrbitMetric g
    edist (graftOrbitRaw g (p 0)) (graftOrbitRaw g (p (Fin.last n))) ≤
      ∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ) := by
  let := graftOrbitMetric g
  exact (edist_le_sum (graftOrbitRaw g ∘ p)).trans
    (Finset.sum_le_sum fun i _ => graftOrbitRaw_edist_le_link g _ _)

theorem graftOrbitRaw_edist_le (g : GraftedData) (x y : GraftRawPoint g) :
    let := graftOrbitMetric g
    edist (graftOrbitRaw g x) (graftOrbitRaw g y) ≤ graftedChainEDistance g x y := by
  let := graftOrbitMetric g
  classical
  unfold graftedChainEDistance
  refine le_iInf₂ fun n p => ?_
  split_ifs with h
  · rw [←h.1,←h.2]
    exact graftOrbitRaw_edist_le_sum g n p
  · exact le_top

private theorem graftOrbitRaw_dist_le (g : GraftedData) (G : GraftMetricRegularity g)
    (x y : GraftRawPoint g) :
    let := graftOrbitMetric g
    dist (graftOrbitRaw g x) (graftOrbitRaw g y) ≤ graftedChainDistance g x y := by
  let := graftOrbitMetric g
  have h := ENNReal.toReal_mono (G.finite x y) (graftOrbitRaw_edist_le g x y)
  simpa only [graftedChainDistance,edist_dist,ENNReal.toReal_ofReal dist_nonneg] using h

/-- The canonical map from the original zero-chain-distance quotient to the
actual hyperbolic orbit quotient. -/
def graftOrbitMap (g : GraftedData) (G : GraftMetricRegularity g) :
    GraftedSurface g G → OrbitSurface (canonicalGraftGroup g) := by
  let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
  let := graftOrbitMetric g
  exact SeparationQuotient.lift (graftOrbitRaw g) (fun x y h => by
    have hd := Metric.inseparable_iff.mp h
    have hle := graftOrbitRaw_dist_le g G x y
    change graftedChainDistance g x y = 0 at hd
    rw [hd] at hle
    exact dist_eq_zero.mp (le_antisymm hle dist_nonneg))

@[simp] theorem graftOrbitMap_piece (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) (z : Triangle) :
    graftOrbitMap g G (graftPiece g G v z) = projection (canonicalGraftGroup g)
      ((canonicalGraftAtlas g).chart v • z.val) := rfl

/-- The map to the actual orbit quotient is nonexpanding. -/
theorem graftOrbitMap_lipschitz (g : GraftedData) (G : GraftMetricRegularity g) :
    let := graftOrbitMetric g
    LipschitzWith 1 (graftOrbitMap g G) := by
  let := graftOrbitMetric g
  let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x⟩ ⟨y⟩
  simp only [NNReal.coe_one,one_mul]
  change dist (graftOrbitRaw g x) (graftOrbitRaw g y) ≤ graftedChainDistance g x y
  exact graftOrbitRaw_dist_le g G x y

end WP.V5.Brownian.BC.GraftDeterministic
