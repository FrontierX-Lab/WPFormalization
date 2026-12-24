import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticFibreCube
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicGRR
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickMetric

/-! The fibre moment is unchanged by choosing the marked Hermitian metric or
the base connection. This includes metrics flat along fibres near nodal sites. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry WP.Geometry.Cohomology MeasureTheory
open WP.Analysis.DifferentialPolynomials

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open ComplexEtale Pieces Forget Forget.Descent Drop Collision Collision.FibrePatch

attribute [local instance] finiteType
attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

private theorem residual_todd : weightedResidual = 57480192 * Cubic.toddDegree := by
  let P := topologicalPsiTheory
  obtain ⟨_,_,_,h44,_⟩ := OnePointTop.three_primitives P
  rw [← defect_eq P,defect,h44,Cubic.todd_degree_defect]

section Change

variable {g n e : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y e} (R : P.Pairs) {L : OpenComplexLineFrames (realDiagram R)}
    (c v : OpenComplexLineConnection (realDiagram R) L)

private theorem cube_change :
    incForm R 3 (curvatureCube R c) = incForm R 3 (curvatureCube R v) := by
  rw [← cube_form R c,← cube_form R v,
    show c.inEvenRing = v.inEvenRing from
    congrArg (DirectSum.of _ 1) (c.firstChernQuotient_eq v)]

private theorem fourth_change :
    incForm R 4 (curvatureFourth R c) = incForm R 4 (curvatureFourth R v) := by
  rw [← fourth_form R c,← fourth_form R v,
    show c.inEvenRing = v.inEvenRing from
    congrArg (DirectSum.of _ 1) (c.firstChernQuotient_eq v)]

end Change

private theorem hr : 2 < 2 * 3 + 0 := by decide
local notation "R" => comparisons (g := 3) (n := 0) hr
local notation "S" => arrows (g := 3) (n := 0) hr
local notation "b" => sourceConnections (g := 3) (n := 0) hr
local notation "k" => logarithmicConnection (g := 3) (n := 0) hr
local notation "U" => baseCover (g := 3) (n := 0) hr
local notation "V" => cover (g := 3) (n := 0) hr
local notation "D₀" => dimension_succ (g := 3) (n := 0) hr
local notation "D" => Drop.division (g := 3) (n := 0) hr

variable (μ : SourceMetric hr) (u : AtlasUnion.LogConnection R (frames hr))

/-- The measured degree with arbitrary metric on the moving cotangent line. -/
def metricMoment : ℝ :=
    ∑ j, ∫ x, ∑ i, ∫ y, localDensity D₀ V D (p := 6) (q := 8) (by decide)
      (curvatureCube S (Pieces.chern S 0 μ)).val i j (x,y)
      ((curvatureFourth R u).val.val ((U).normalized R j).target x) ∂parameterMeasure

set_option maxHeartbeats 1500000 in
-- Disintegrate both choices on the same oriented patches.
theorem metric_todd :
    metricMoment μ u = 75899 / 322560 + 57480192 * Cubic.toddDegree := by
  rw [← residual_todd,← fibre_residual]
  have J := Drop.aligned (g:=3) (n:=0) hr
  have ho := Drop.oriented (g:=3) (n:=0) hr
  unfold metricMoment cubeMoment
  rw [← J.projected ho (p:=3) (q:=4) (by decide)
        (curvatureCube S (Pieces.chern S 0 μ)) (curvatureFourth R u),
      ← J.projected ho (p:=3) (q:=4) (by decide)
        (curvatureCube S ((b) 0)) (curvatureFourth R k),
      cube_change S (Pieces.chern S 0 μ) ((b) 0),fourth_change R u k]

/-- The same identity is realized by a metric flat on vertical disks near the nodal locus. -/
theorem flat_todd :
    ∃ μ : SourceMetric hr, Drop.Extension.FlatAtSites hr (forget hr).nodeLocus μ ∧
      ∀ u, metricMoment μ u = 75899 / 322560 + 57480192 * Cubic.toddDegree := by
  obtain ⟨m,hm⟩ := Drop.Extension.thick_metric hr
  exact ⟨m,Drop.Extension.flat_nodes hr hm,metric_todd m⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
