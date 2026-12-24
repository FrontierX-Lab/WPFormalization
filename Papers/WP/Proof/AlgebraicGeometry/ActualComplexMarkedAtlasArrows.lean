import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedAtlasPieces

/-! A smooth real chart diagram with one arrow for every original
complex comparison point over every pair of parameter values. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

abbrev Pairs (P : Pieces Y d) := ∀ i j, P.Pair i j

def pairs (P : Pieces Y d) (hY : StableMarkedFamilyOver.chartAtlas Y)
    (hr : 2 < 2 * g + n) : P.Pairs := fun i j => (P.exists_pair hY hr i j).some

structure Arrow (R : P.Pairs) where
  i : Index Y
  j : Index Y
  x : Model d
  y : Model d
  w : Point (R i j).W
  hx : x ∈ (P i).coordinates.domain
  hy : y ∈ (P j).coordinates.domain
  left : w ≫ (R i j).span.left = (P i).coordinates.point x
  right : w ≫ (R i j).span.right = (P j).coordinates.point y

namespace Arrow

variable {R : P.Pairs} (a : Arrow R)

def branch : Comparison (P a.i).coordinates (P a.j).coordinates (R a.i a.j).span.left
    (R a.i a.j).span.right a.w a.x a.y := by
  let _ := (R a.i a.j).affine
  let _ := (P a.i).affine
  let _ := (P a.j).affine
  let _ := (R a.i a.j).left
  let _ := (R a.i a.j).right
  exact (Comparison.exists_at (R a.i a.j).span.comm a.hx a.hy a.left a.right).some

end Arrow

variable (R : P.Pairs)

def diagram : OpenSmoothChartArrows (Index Y) (Arrow R) (Model d) where
  chart i := (P i).coordinates.domain
  chartOpen i := (P i).coordinates.isOpen
  source a := a.i
  target a := a.j
  overlap a := a.branch.change.source
  overlapOpen a := a.branch.change.open_source
  overlapSub a := a.branch.source
  arrow a := a.branch.change
  mapsTo a _ hz := a.branch.target (a.branch.change.map_source hz)
  smooth a := a.branch.smooth

theorem biholomorphic (a : Arrow R) :
    AnalyticOnNhd ℂ ((diagram R).arrow a) ((diagram R).overlap a) ∧
      AnalyticOnNhd ℂ a.branch.change.symm a.branch.change.target ∧
      Set.BijOn ((diagram R).arrow a) ((diagram R).overlap a) a.branch.change.target :=
  ⟨a.branch.analytic, a.branch.analytic_inv, a.branch.change.bijOn⟩

variable [∀ i, LocallyOfFiniteType (Y i).ground]

def marked : MarkedComplexCharts (diagram R) g n where
  B i := (P.family i).base
  base i := (P.family i).ground
  family i := (P.family i).family
  chart i := by
    let _ := (P i).affine
    let _ := (P i).immersion
    exact (P i).coordinates.toChart
  W a := (R a.i a.j).W
  span a := (R a.i a.j).span
  comparison a := by
    let _ := (R a.i a.j).affine
    let _ := (R a.i a.j).left
    let _ := (P a.i).immersion
    exact a.branch.toChart
  source a z hz := a.branch.left z hz
  target a z hz := a.branch.right z hz

def frames (k : Fin n) : (marked R).Frames k := fun i => (P i).frames k

theorem realizes {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (w : Point (R i j).W)
    (hl : w ≫ (R i j).span.left = (P i).coordinates.point x)
    (hr : w ≫ (R i j).span.right = (P j).coordinates.point y) :
    let a : Arrow R := ⟨i, j, x, y, w, hx, hy, hl, hr⟩
    ∃ h : x ∈ (diagram R).overlap a, (diagram R).arrow a x = y ∧
      ((marked R).comparison a).point ⟨x, h⟩ = w := by
  intro a
  exact ⟨a.branch.center, a.branch.maps_center, a.branch.at_center⟩

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
