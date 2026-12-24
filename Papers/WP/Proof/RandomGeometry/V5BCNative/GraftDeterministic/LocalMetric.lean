import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Projection
import Papers.WP.Proof.Local.Targets.NativePointedQuotientLifting

/-! The exact local metric on the original closed triangle maps. -/
noncomputable section
open Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot DecorationPath CanonicalGraftAtlas
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Stage1.NativeQuotient

/-- On a small ball in any actual triangle, including at its sides,
the original piece map preserves the full chain distance. -/
theorem graftPiece_local_isometry (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) (z : Triangle) :
    ∃ r > 0, Isometry (fun a : ball z r => graftPiece g G v a.val) := by
  let Γ := canonicalGraftGroup g
  let : MetricSpace (OrbitSurface Γ) :=
    metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  let A := (canonicalGraftAtlas g).chart v
  obtain ⟨r,hr,hIso⟩ := native_projection_local_isometry quotientClassicalGeometry Γ (A • z.val)
  refine ⟨r,hr,Isometry.of_dist_eq ?_⟩
  intro a b
  have hi := (isometry_smul ℍ A).dist_eq
  let u : ball (A • z.val) r :=
    ⟨A • a.val.val, by simpa only [mem_ball,hi,Subtype.dist_eq] using a.property⟩
  let w : ball (A • z.val) r :=
    ⟨A • b.val.val, by simpa only [mem_ball,hi,Subtype.dist_eq] using b.property⟩
  have hComp : dist (projection Γ (A • a.val.val)) (projection Γ (A • b.val.val)) =
      dist (A • a.val.val) (A • b.val.val) := hIso.dist_eq u w
  have hCompare := (graftOrbitMap_lipschitz g G).dist_le_mul
    (graftPiece g G v a.val) (graftPiece g G v b.val)
  rw [graftOrbitMap_piece,graftOrbitMap_piece] at hCompare
  simp only [NNReal.coe_one,one_mul] at hCompare
  rw [hComp,hi] at hCompare
  exact le_antisymm (piece_dist_le g G v a.val b.val) hCompare

end WP.V5.Brownian.BC.GraftDeterministic
