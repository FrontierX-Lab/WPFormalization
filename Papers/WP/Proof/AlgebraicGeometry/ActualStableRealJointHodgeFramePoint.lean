import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFrameFactors

/-! The same fibrewise isomorphism in the integration charts and the Hodge frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)


structure Frame (i : Idx) (x : Model d) where
  inside : x ∈ (P i).coordinates.domain
  center : (families st i.1).base
  v : Point (Spec (Chart.patch i.1 center).ring)
  projects : v ≫ (Chart.patch i.1 center).inc = base i x

namespace Frame

variable {i j : Idx} {x y : Model d} (A : Frame i x) (B : Frame j y)
    (f : (P).curve i x ⟶ (P).curve j y)

local notation "r" => Neighbourhood.inc (Chart.patch (Sigma.fst i) (Frame.center A))
local notation "s" => Neighbourhood.inc (Chart.patch (Sigma.fst j) (Frame.center B))
local notation "D" => Chart.original (Sigma.fst i) (Sigma.fst j) (Frame.center A) (Frame.center B)

abbrev original :=
  MarkedChartSpan.composeRight (P j).j
    (MarkedChartSpan.composeRight (P i).j
      ((P).comparisonOfIso A.inside B.inside f).flip).flip

def framed := (((A.original B f).flip.liftRight r A.v A.projects).flip.liftRight s B.v B.projects)

def Represents (w : Point (Chart.scheme A.center B.center)) : Prop :=
  (A.framed B f).Factors (D).span w

def point : Point (Chart.scheme A.center B.center) :=
  ((D).universal (A.framed B f)).choose

theorem point_spec : A.Represents B f (A.point B f) :=
  ((D).universal (A.framed B f)).choose_spec.1

theorem point_unique {w : Point (Chart.scheme A.center B.center)}
    (hw : A.Represents B f w) : w = A.point B f :=
  ((D).universal (A.framed B f)).unique hw (A.point_spec B f)

theorem left : A.point B f ≫ Chart.source A.center B.center = A.v := (A.point_spec B f).1

theorem right : A.point B f ≫ Chart.target A.center B.center = B.v := (A.point_spec B f).2.1

abbrev ambient (i j : Idx) :=
  MarkedChartSpan.composeRight (P j).j
    (MarkedChartSpan.composeRight (P i).j (R₀ i j).span.flip).flip

local notation "C" => ambient i j

theorem detected (z : Point (pullback (pullback.fst (C).left r ≫ (C).right) s))
    {w : Point (R₀ i j).W}
    (hw : ((P).comparisonOfIso A.inside B.inside f).Factors (R₀ i j).span w)
    (hz : z ≫ pullback.fst _ s ≫ pullback.fst (C).left r = w)
    (hl : z ≫ pullback.fst _ s ≫ pullback.snd (C).left r = A.v)
    (hr : z ≫ pullback.snd _ s = B.v) :
    (A.framed B f).Factors (((C).flip.restrictRight r).flip.restrictRight s) z := by
  have he : (A.original B f).Factors (C) ((z ≫ pullback.fst _ s) ≫ pullback.fst (C).left r) := by
    rw [Category.assoc,hz]
    exact hw.turned.forgetRight.turned.forgetRight
  rw [← Category.assoc] at hl
  exact (he.turned.restrict A.projects hl).turned.restrict B.projects hr

end Frame
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
