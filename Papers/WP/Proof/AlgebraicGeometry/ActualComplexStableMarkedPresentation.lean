import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedAtlasRealCoordinates
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasCohomologyDimension

/-! From a smooth algebraic étale atlas in the expected dimension
to a real de Rham diagram of complex points, with biholomorphic coordinate
changes and simultaneous frames of the genuine marked cotangents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology
open scoped ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

abbrev curveAt {I A : Type} {C : OpenSmoothChartArrows I A (RealModel d)}
    (X : MarkedComplexCharts C g n) (i : I) (x : C.chart i) :=
  cartesianStableFamily (X.family i) ((X.chart i).point x)

structure Presentation (g n : ℕ) where
  I : Type
  A : Type
  C : OpenSmoothChartArrows I A (RealModel (dimension g n))
  X : MarkedComplexCharts C g n
  frames : ∀ j, X.Frames j
  injective : ∀ i, Function.Injective (X.chart i).point
  covers : ∀ F : StableMarkedCurveFamily ground g n,
    ∃ i x, Nonempty (F ⟶ curveAt X i x)
  comparison : ∀ (i j : I) (x : C.chart i) (y : C.chart j),
    Nonempty (curveAt X i x ⟶ curveAt X j y) ↔
      ∃ a, C.source a = i ∧ C.target a = j ∧ x.val ∈ C.overlap a ∧ C.arrow a x.val = y.val
  universal : ∀ a, (X.span a).Universal
  finite : ∀ a, IsFinite (X.span a).overPair.hom
  left : ∀ a, Etale (X.span a).left
  right : ∀ a, Etale (X.span a).right
  biholomorphic : ∀ a,
    ∃ b : OpenPartialHomeomorph (Model (dimension g n)) (Model (dimension g n)),
      C.overlap a = complexify _ ⁻¹' b.source ∧
      C.arrow a = (complexify _).symm ∘ b ∘ (complexify _) ∧
      AnalyticOnNhd ℂ b b.source ∧ AnalyticOnNhd ℂ b.symm b.target

def presentation {Y : ι → Family g n} [∀ i, SmoothOfRelativeDimension (dimension g n)
    (Y i).ground] (hY : StableMarkedFamilyOver.chartAtlas Y) (hr : 2 < 2 * g + n) :
    Presentation g n := by
  let P := pieces Y (dimension g n)
  let R := P.pairs hY hr
  let _ (i : ι) : LocallyOfFiniteType (Y i).ground := by
    have : Smooth (Y i).ground := SmoothOfRelativeDimension.smooth (dimension g n) _
    infer_instance
  refine ⟨Index Y, Pieces.Arrow R, Pieces.realDiagram R, Pieces.realMarked R,
    Pieces.realFrames R, ?_, Pieces.real_covers R hY, Pieces.real_overlap_iff R,
    fun a => (R a.i a.j).universal, fun a => (R a.i a.j).finite,
    fun a => (R a.i a.j).left, fun a => (R a.i a.j).right, ?_⟩
  · intro i x y h
    apply Subtype.ext
    apply (complexify (dimension g n)).injective
    exact (P i).coordinates.injOn x.property y.property h
  · exact fun a => ⟨a.branch.change, rfl, rfl, a.branch.analytic, a.branch.analytic_inv⟩

namespace Presentation

variable (P : Presentation g n)

abbrev realCohomology (k : ℕ) := P.C.cohomology k

theorem above_dimension (k : ℕ) (hk : 2 * dimension g n < k) :
    IsZero (P.realCohomology k) := by
  apply P.C.cohomology_isZero_of_finrank_lt
  simpa [RealModel, RealChartPoint, Module.finrank_pi] using hk

abbrev Connections := ∀ j, OpenComplexLineConnection P.C (P.X.line j (P.frames j))

def psi (D : P.Connections) (j : Fin n) : P.C.evenClass 1 := P.X.realPsi P.frames D j

theorem psi_independent (D : P.Connections) (T : ∀ j, P.X.Frames j)
    (D' : ∀ j, OpenComplexLineConnection P.C (P.X.line j (T j))) :
    P.psi D = P.X.realPsi T D' :=
  P.X.realPsi_eq P.frames T D D'

end Presentation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
