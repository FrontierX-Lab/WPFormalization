import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityConformal

/-! Repartitioning two scalar potentials and an area form on the moving
curve. Values need to match only where the two partition terms contribute.
The change of the residual curvature is derived from the first potential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol


namespace FibreIntegral.Relative


open MeasureTheory

namespace Density

variable {ι κ : Type} [Fintype ι] [Fintype κ]


variable {L : Slice ι} {U : Slice κ}

structure Disk (L : Slice ι) (U : Slice κ) (i : ι) (j : κ) where
  change : OpenPartialHomeomorph ℂ ℂ
  holomorphic : ∀ z ∈ change.source, DifferentiableAt ℂ change z
  left : ℂ → ℝ
  right : ℂ → ℝ
  cl : Continuous left
  cr : Continuous right
  from_left : ∀ z, L.cover.wt i z ≠ 0 → left z ≠ 0 → z ∈ change.source
  from_right : ∀ z, U.cover.wt j z ≠ 0 → right z ≠ 0 → z ∈ change.target
  read : ∀ z ∈ change.source, left z = U.cover.wt j (change z) ∧
    L.cover.wt i z = right (change z)
  scalar : ∀ z, L.cover.wt i z ≠ 0 → left z ≠ 0 →
    L.first i z = U.first j (change z) ∧ L.second i z = U.second j (change z)
  form : ∀ z, L.cover.wt i z ≠ 0 → left z ≠ 0 →
    L.omega i z = |(fderiv ℝ change z).det| * U.omega j (change z)

variable {i : ι} {j : κ} (D : Disk L U i j)

omit [Fintype ι] [Fintype κ] in
theorem Disk.residual {z : ℂ} (hw : L.cover.wt i z ≠ 0) (hl : D.left z ≠ 0) :
    L.residual i z = |(fderiv ℝ D.change z).det| * U.residual j (D.change z) := by
  have he : L.first i =ᶠ[𝓝 z] U.first j ∘ D.change := by
    filter_upwards [(L.cover.continuous i).continuousAt.eventually_ne hw,
      D.cl.continuousAt.eventually_ne hl] with y hy hk
    exact (D.scalar y hy hk).1
  rw [Slice.residual,Slice.residual,D.form z hw hl,mul_sub,
    coefficient D.holomorphic (D.from_left z hw hl) (L.smooth i) (U.smooth j) he]

def Disk.coordinate : Coordinate (L.cover.wt i) (U.cover.wt j) (L.value i) (U.value j) where
  change := D.change
  differentiable := D.holomorphic
  left := D.left
  right := D.right
  cl := D.cl
  cr := D.cr
  from_left := D.from_left
  from_right := D.from_right
  read := D.read
  density z _ hw hl := by
    rw [Slice.value,Slice.value,D.form z hw hl,D.residual hw hl,
      (D.scalar z hw hl).1,(D.scalar z hw hl).2]
    ring

structure Match (L : Slice ι) (U : Slice κ) where
  disk : ∀ i j, Disk L U i j
  source : ∀ i z, L.cover.wt i z ≠ 0 → L.value i z ≠ 0 → (∑ j, (disk i j).left z) = 1
  target : ∀ j z, U.cover.wt j z ≠ 0 → U.value j z ≠ 0 → (∑ i, (disk i j).right z) = 1

def Match.transfer (H : Match L U) : Transfer L.cover U.cover L.value U.value where
  coord i j := (H.disk i j).coordinate
  source := H.source
  target := H.target

theorem Match.equal (H : Match L U) : L.height = U.height :=
  Slice.equal H.transfer

end Density

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
