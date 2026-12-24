import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionTarget
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchSpecialFibrePairs
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceCommonOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalPointwiseEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableNormalizedMarkedIdeal

/-! A field projection is nodal when each closed point is smooth or has a nodal chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra

variable {k : Type} [Field k] {X : Scheme.{0}}

abbrev Good (q : X ⟶ pt k) (x : X) :=
  SmoothAt q x ∨ Nonempty (NodeNeighbourhood q x)

theorem atWorstNodal_of_closed (q : X ⟶ pt k) [LocallyOfFiniteType q]
    (h : ∀ x : X, IsClosed ({x} : Set X) → Good q x) : AtWorstNodal q := by
  let _ : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace q
  let U : Set X := {x | Good q x}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases hx with ⟨Y,j,hj,y,hy,hd⟩|⟨N⟩
    · apply Filter.mem_of_superset (j.isOpenMap.isOpen_range.mem_nhds
        (show x ∈ Set.range j from ⟨y,hy⟩))
      rintro _ ⟨t,rfl⟩
      exact Or.inl ⟨Y,j,hj,t,rfl,hd⟩
    obtain ⟨N⟩ := N
    let _ := N.curveEtale
    let _ := N.nodeEtale
    apply Filter.mem_of_superset (N.toCurve.isOpenMap.isOpen_range.mem_nhds
      (show x ∈ Set.range N.toCurve from ⟨N.point,N.curve_point⟩))
    rintro _ ⟨t,rfl⟩
    apply actualNodalPoint_of_etaleLift q N.toCurve t
    rw [N.ground_square]
    exact atWorstNodal_comp_etale N.toNode _ (node_atWorstNodal k) t
  intro x
  by_contra hx
  obtain ⟨z,hz,hz'⟩ := nonempty_inter_closedPoints (Z := Uᶜ) ⟨x,hx⟩
    hu.isClosed_compl.isLocallyClosed
  exact hz (h z hz')
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
