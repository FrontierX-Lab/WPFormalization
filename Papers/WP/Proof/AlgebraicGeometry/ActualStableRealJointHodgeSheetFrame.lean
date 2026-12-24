import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFrameComposition

/-! Identify the Hodge branch of a partition sheet with its actual marked isomorphism. -/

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


namespace Frame

variable {i j : Idx} {x y : Model d} (A : Frame i x) (B : Frame j y)
    (f : (P).curve i x ⟶ (P).curve j y)

local notation "r" => Neighbourhood.inc (Chart.patch (Sigma.fst i) (Frame.center A))
local notation "s" => Neighbourhood.inc (Chart.patch (Sigma.fst j) (Frame.center B))
local notation "D" => Chart.original (Sigma.fst i) (Sigma.fst j) (Frame.center A) (Frame.center B)
local notation "C" => ambient i j

theorem detected_point {z : Point (pullback (pullback.fst (C).left r ≫ (C).right) s)}
    {w : Point (R₀ i j).W}
    (hw : ((P).comparisonOfIso A.inside B.inside f).Factors (R₀ i j).span w)
    (hz : z ≫ pullback.fst _ s ≫ pullback.fst (C).left r = w)
    {t : pullback (pullback.fst (C).left r ≫ (C).right) s ⟶ (D).W}
    (ht : (((C).flip.restrictRight r).flip.restrictRight s).Factors (D).span t)
    {v : Point (D).W} (hv : z ≫ t = v)
    (hl : v ≫ Chart.source A.center B.center = A.v)
    (hr : v ≫ Chart.target A.center B.center = B.v) :
    v = A.point B f := by
  subst v
  apply A.point_unique B f
  refine (A.detected B f z hw hz ?_ ?_).trans ht
  · rw [Category.assoc, show Chart.source A.center B.center = (D).span.left from rfl,ht.1] at hl
    exact hl
  · rw [Category.assoc, show Chart.target A.center B.center = (D).span.right from rfl,ht.2.1] at hr
    exact hr

def atSource (i : Idx) (z : (P i).coordinates.domain) : Frame i z.val :=
  ⟨z.property,(patch i z.property).x,(patch i z.property).param z.val,
    (patch_projects i z.property).self_of_nhds⟩

end Frame

namespace FramedCover

open Realization

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)
  (k : Fin U.n)

abbrev Labels := (P).Sheets i (U.piece k).target z.val (U.piece k).support

def index : U.Labels i z k ≃ U.FibreAt i z k :=
  Pieces.sheetEquiv (R₀) z.property (U.piece k).inside

abbrev sheet (a : U.Labels i z k) : U.Sheets i z := ⟨k,U.index i z k a⟩

def atTarget (y : (U.piece k).support) : Frame (U.piece k).target y.val :=
  ⟨(U.piece k).inside y.property,(U.window k).x,(U.window k).param y.val,
    ((U.window k).projects _ y.property).self_of_nhds⟩

variable (a : U.Labels i z k)
local notation "l" => sheet U i z k a

theorem center : U.position i z l z.val = a.1.val :=
  (U.chart i z l).center

theorem arrow_point :
    (U.arrow i z l).branch z.val =
      (Frame.atSource i z).point (U.atTarget k a.1) a.2 := by
  let A := patch i z.property
  let B := U.framedTarget i z l
  let C := U.span i z l
  obtain ⟨t,_,he⟩ := (U.realizes i z l).choose_spec
  obtain ⟨h₁,h₂⟩ := he.self_of_nhds
  have hw := h₁.trans (U.chart i z l).lift.at_center
  refine Frame.detected_point (Frame.atSource i z) (U.atTarget k a.1) a.2 (z := t z.val)
    (w := (U.index i z k a).val.2) (t := transport A B C) (v := (U.arrow i z l).branch z.val)
    (Pieces.valueOf_spec (R₀) z.property (U.piece k).inside a)
    hw (factors A B C) h₂ (U.arrow i z l).lift.projects.self_of_nhds ?_
  have h := (U.arrow i z l).target.self_of_nhds
  exact h.trans (congrArg (U.window k).param (U.center i z k a))

end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
