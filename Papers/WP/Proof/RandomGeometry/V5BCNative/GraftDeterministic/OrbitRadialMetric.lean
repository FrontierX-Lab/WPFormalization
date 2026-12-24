import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.OrbitEmbedding

/-! For all sufficiently close points of the original graft, the distances
from the center agree with the actual native quotient distances. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot CanonicalGraftAtlas
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient

/-- The original chain metric and the native quotient metric give equal
distances from a graft point to all sufficiently close graft points. -/
theorem graftOrbitMap_local_radial_dist (g : GraftedData) (G : GraftMetricRegularity g)
    (o : GraftedSurface g G) :
    let := metricSpaceFromSpecification (canonicalGraftGroup g)
      (quotientGeometrySpecification (canonicalGraftGroup g))
    ∃ r > 0, ∀ x : GraftedSurface g G, dist x o < r →
      dist (graftOrbitMap g G x) (graftOrbitMap g G o) = dist x o := by
  let Γ := canonicalGraftGroup g
  let Q := quotientGeometrySpecification Γ
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ Q
  let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
  obtain ⟨⟨v,q⟩,rfl⟩ := SeparationQuotient.surjective_mk o
  let o := graftPiece g G v q
  let A := (canonicalGraftAtlas g).chart v
  let f := graftOrbitMap g G
  obtain ⟨U,hU,hq,hLocal⟩ := graftOrbit_local_lifts g G v q
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hU q.val hq
  refine ⟨r,hr,?_⟩
  intro x hx
  change dist x o < r at hx
  change dist (f x) (f o) = dist x o
  have hNonexpanding := (graftOrbitMap_lipschitz g G).dist_le_mul x o
  simp only [NNReal.coe_one,one_mul] at hNonexpanding
  have hO : f o = projection Γ (A • q.val) := graftOrbitMap_piece g G v q
  obtain ⟨z,hZ⟩ := projection_surjective Γ (f x)
  have hQuot : dist (f o) (f x) = orbitDistance Γ (A • q.val) z := by
    rw [hO,←hZ,installed_dist_eq Γ Q,quotientDistance_projection]
  obtain ⟨a,ha⟩ := exists_orbitDistance_eq_dist Γ (A • q.val) z
  let w := A⁻¹ • (a • z)
  have hAct : A • w = a • z := smul_inv_smul A _
  have hD : dist w q.val = dist (f x) (f o) := by
    calc
      _ = dist (A • w) (A • q.val) := ((isometry_smul ℍ A).dist_eq _ _).symm
      _ = dist (A • q.val) (a • z) := by rw [hAct,dist_comm]
      _ = dist (f o) (f x) := ha.symm.trans hQuot.symm
      _ = _ := dist_comm _ _
  have hw : w ∈ U := hBall (hD.trans_lt (hNonexpanding.trans_lt hx))
  obtain ⟨y,hy,hDist⟩ := hLocal w hw
  have hy' : f y = f x := by
    change f y = projection Γ (A • w) at hy
    rwa [hAct,projection_smul,hZ] at hy
  have hEq := graftOrbitMap_injective g G hy'
  rw [hEq,hD] at hDist
  exact le_antisymm hNonexpanding hDist

end WP.V5.Brownian.BC.GraftDeterministic
