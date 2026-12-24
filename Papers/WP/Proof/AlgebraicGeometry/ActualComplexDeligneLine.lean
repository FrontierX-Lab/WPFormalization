import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedHermitianMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneChartCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSimultaneousFrames

/-! The actual holomorphic second determinant difference on complex étale charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

open WP.AlgebraicGeometry.MarkedCurves.Deligne

abbrev DetFrames (P : Pieces Y d) :=
  ∀ i, TripleFrame (P.family i).family

variable (R : P.Pairs) (k : DetFrames P)

def detCoeff (i j : Index Y) : Γ((R i j).W, ⊤)ˣ :=
  let _ := (R i j).affine
  chartCoefficient (R i j).span (k i) (k j)

def detFactor (i j : Index Y) (w : Point (R i j).W) : ℂ :=
  complexPointEval w (detCoeff R k i j).val

theorem detFactor_nonzero (i j : Index Y) (w : Point (R i j).W) :
    detFactor R k i j w ≠ 0 :=
  ((detCoeff R k i j).isUnit.map (complexPointEval w)).ne_zero

theorem detFactor_analytic (a : Arrow R) :
    AnalyticOnNhd ℂ (fun x => detFactor R k a.i a.j (a.branch.point x))
      ((diagram R).overlap a) := by
  intro x hx
  exact (show RegularNear _ x from a.branch.regular x hx).self_of_nhds
    (detCoeff R k a.i a.j).val

def detLine : OpenComplexLineFrames (diagram R) where
  changeFrame a x := detFactor R k a.i a.j (a.branch.point x)
  smooth a x hx :=
    ((detFactor_analytic R k a x hx).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  nonzero a x _ := detFactor_nonzero R k a.i a.j (a.branch.point x)

def detReal := (changeMap R).pullbackLineFrames (detLine R k)

def detChern (m : Hermitian.Metric (detLine R k)) :
    OpenComplexLineConnection (realDiagram R) (detReal R k) :=
  (changeMap R).pullbackLineConnection (m.connection (fun a => a.branch.analytic)
    (detFactor_analytic R k))

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
