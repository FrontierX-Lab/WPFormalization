import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNearby

/-! Continuations of supported sheets retain their parameter and weight germs. -/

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


namespace FramedCover

variable (U : FramedCover) (i : Idx) (z y : (P i).coordinates.domain)

namespace Regular

variable {U i z y} (h : U.Regular i z y) (a : U.Sheets i y)

theorem comparison_germ :
    ∀ᶠ t in 𝓝 y.val, (U.chart i z (h.embedding a)).point t = (U.chart i y a).point t := by
  let f := U.chart i z (h.embedding a)
  let g := U.chart i y a
  refine g.lift.unique (p := id) (c := f.point) tendsto_id ?_ (h.left (h.embedding a))
  intro r
  have he : f.point y.val = a.2.val.2 := congrArg Prod.snd (h.extend_spec a)
  rw [← he]
  exact ((show RegularNear _ y.val from
    h.analytic (h.embedding a)).self_of_nhds r).continuousAt

theorem position_germ :
    ∀ᶠ t in 𝓝 y.val, U.position i z (h.embedding a) t = U.position i y a t := by
  filter_upwards [h.comparison_germ a,h.right (h.embedding a),(U.chart i y a).side]
    with t ht hu hv
  apply (P (U.destination i y a)).coordinates.injOn hu.1 hv.2.1
  exact hu.2.symm.trans ((congrArg (· ≫ (R₀ i (U.destination i y a)).span.right) ht).trans hv.2.2)

theorem weight_germ :
    U.weight i y a =ᶠ[𝓝 y.val] U.weight i z (h.embedding a) :=
  (h.position_germ a).mono fun _ ht => congrArg (U.piece a.1).weight ht.symm

end Regular
end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
