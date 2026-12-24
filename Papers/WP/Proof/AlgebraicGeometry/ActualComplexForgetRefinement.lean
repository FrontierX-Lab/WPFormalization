import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetComparisonGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSignedForgetful

/-! Local maps of charts and the two strict maps from their common refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

variable {I J A B E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : OpenSmoothChartArrows I A E} {D : OpenSmoothChartArrows J B F}

/-- A map on open charts with a comparison arrow on a neighbourhood of every overlap point. -/
structure LocalMap (C : OpenSmoothChartArrows I A E) (D : OpenSmoothChartArrows J B F) where
  onIndex : I → J
  onChart : I → E → F
  mapsChart : ∀ i, Set.MapsTo (onChart i) (C.chart i) (D.chart (onIndex i))
  smooth : ∀ i, ContDiffOn ℝ ∞ (onChart i) (C.chart i)
  onArrow : ∀ a : A, C.overlap a → B
  source : ∀ a x, D.source (onArrow a x) = onIndex (C.source a)
  target : ∀ a x, D.target (onArrow a x) = onIndex (C.target a)
  agrees : ∀ a (_ : C.overlap a), E → Prop
  germ : ∀ a (x : C.overlap a), ∀ᶠ y in 𝓝 x.val,
    onChart (C.source a) y ∈ D.overlap (onArrow a x) ∧
    D.arrow (onArrow a x) (onChart (C.source a) y) = onChart (C.target a) (C.arrow a y) ∧
    agrees a x y

namespace LocalMap

variable (L : LocalMap C D)

abbrev Branch (C : OpenSmoothChartArrows I A E) := Σ a : A, C.overlap a

def domain (a : A) (x : C.overlap a) : Set E := interior { y |
    y ∈ C.overlap a ∧ L.onChart (C.source a) y ∈ D.overlap (L.onArrow a x) ∧
    D.arrow (L.onArrow a x) (L.onChart (C.source a) y) = L.onChart (C.target a) (C.arrow a y) ∧
    L.agrees a x y }

theorem center (a : A) (x : C.overlap a) : x.val ∈ L.domain a x :=
  mem_interior_iff_mem_nhds.mpr ((C.overlapOpen a).eventually_mem x.property |>.and (L.germ a x))

def refined : OpenSmoothChartArrows I (Branch C) E where
  chart := C.chart
  chartOpen := C.chartOpen
  source b := C.source b.1
  target b := C.target b.1
  overlap b := L.domain b.1 b.2
  overlapOpen _ := isOpen_interior
  overlapSub b _ hy := C.overlapSub b.1 (interior_subset hy).1
  arrow b := C.arrow b.1
  mapsTo b _ hy := C.mapsTo b.1 (interior_subset hy).1
  smooth b := (C.smooth b.1).mono fun _ hy => (interior_subset hy).1

theorem full (a : A) (x : C.overlap a) : x.val ∈ L.refined.overlap ⟨a,x⟩ := L.center a x

theorem agree (b : Branch C) {y : E} (hy : y ∈ L.refined.overlap b) :
    L.agrees b.1 b.2 y := (interior_subset hy).2.2.2

def forget : OpenSmoothChartMap L.refined D where
  onIndex := L.onIndex
  onChart := L.onChart
  mapsChart := L.mapsChart
  smooth := L.smooth
  onArrow b := L.onArrow b.1 b.2
  source_eq b := L.source b.1 b.2
  target_eq b := L.target b.1 b.2
  mapsOverlap _ _ hy := (interior_subset hy).2.1
  commutes _ _ hy := (interior_subset hy).2.2.1

def restrict : OpenSmoothChartMap L.refined C where
  onIndex := id
  onChart _ := id
  mapsChart _ _ h := h
  smooth _ := contDiffOn_id
  onArrow b := b.1
  source_eq _ := rfl
  target_eq _ := rfl
  mapsOverlap _ _ hy := (interior_subset hy).1
  commutes _ _ _ := rfl

theorem forms_eq (n : ℕ) : L.refined.forms n = C.forms n := by
  ext α
  constructor
  · intro h
    exact ⟨h.1,h.2.1, fun a y hy => h.2.2 ⟨a,⟨y,hy⟩⟩ y (L.full a ⟨y,hy⟩)⟩
  intro h
  exact ⟨h.1,h.2.1, fun b y hy => h.2.2 b.1 y (interior_subset hy).1⟩

end LocalMap

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
