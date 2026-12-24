import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.ClassicalRealization
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Literal finite origin-cusp distance on the SAME physical BC realization.
The origin cusp is the final label, not the implicit incoming leaf cusp. -/
noncomputable section
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.OriginCactusProposal
open Common WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry

def unitCuspRegion {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
    (j : Fin n) : Set (OrbitSurface Γ) :=
  {p | ∃ z : ℍ, 1 < z.im ∧ projection Γ
    ((QuotientGroup.mk (C.atlas.scaling (C.labels j)) : PSL2) • z)=p}

def finiteOriginRegion (t : FiniteTree) (R : FiniteRealization t) :
    Set (GluedSurface (.inl t) R.geometry.regular.metric) :=
  R.geometry.isometry ⁻¹' unitCuspRegion R.cusps ⟨t.1.numLeaves+1,by omega⟩

def finiteUnitOriginHorocycle (t : FiniteTree) (R : FiniteRealization t) :
    Set (GluedSurface (.inl t) R.geometry.regular.metric) :=
  R.geometry.isometry ⁻¹' cuspUnitHorocycle R.cusps ⟨t.1.numLeaves+1,by omega⟩

open Classical in
/-- Signed distance to the ACTUAL unit origin horocycle: negative inside
that same period-one cusp, positive outside. No abstract height is supplied. -/
def finiteSignedOriginDistance (t : FiniteTree) (R : FiniteRealization t)
    (p : GluedSurface (.inl t) R.geometry.regular.metric) : ℝ :=
  if p ∈ finiteOriginRegion t R then -Metric.infDist p (finiteUnitOriginHorocycle t R)
  else Metric.infDist p (finiteUnitOriginHorocycle t R)

lemma finite_horocycle_same_literal (t : FiniteTree) (R : FiniteRealization t) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t))
    finiteUnitOriginHorocycle t R=finiteOriginHorocycle t R.geometry.regular.metric := by
  let _ := R.verticesFinite
  let _ := Fintype.ofFinite (Vertex (.inl t))
  let _ := metricSpaceFromSpecification (actualGroup R.geometry.atlas R.geometry.holonomy) R.geometry.orbitGeometry
  rw [finiteUnitOriginHorocycle,←R.origin_normalization]
  exact R.geometry.isometry.injective.preimage_image _

/-- The physical signed edge length uses the existing total-origin scale,
not the relative root-zero trajectory label. -/
def finitePhysicalEdgeLevel (t : FiniteTree) (R : FiniteRealization t)
    (v : Vertex (.inl t)) : ℝ :=
  letI := R.verticesFinite
  letI := Fintype.ofFinite (Vertex (.inl t))
  finitePhysicalSignedLength t v / 2

end WP.V5.Brownian.BC.OriginCactusProposal
