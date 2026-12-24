import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeUnique

/-! Equality of the curvature fields extends across the critical set of a cuff chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

namespace Drop.Genus

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀
local notation "J₀" => SmoothCurves.rotation d₀
variable {i : Index (families h)} {x : RealModel (WP.dimension g n)}

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
    {D : ReferencePants G P g} {M : WPSource.GeometricMarkingGroup P}
    {C : BorderedWP.InversePrecompositionAction P 0 M}
    {J : Identification g C}

theorem native_curvature_eq [Countable (MappingClass P M)] (hn : 0 < n)
    (F : ClassicalFNCoordinates D 0) (N N' : Scalar h 0) (H : Height h)
    (hN : GoodPotential h N) (hs : CuffSites (hr := h) F C J (N.metrics.curvature 0))
    (hr : Recharts (hr := h) C J (N.metrics.curvature 0))
    (hr' : Recharts (hr := h) C J (N'.metrics.curvature 0))
    (hx : x ∈ smoothOpen h i) :
    N.metrics.curvature 0 i x = N'.metrics.curvature 0 i x := by
  have ha := frequent_regular F C J _ hs (fun j y hy =>
    Surface.semipositive_liouville h N j hy (hN.1 j y hy)) i x hx
  by_contra he
  have hc := ((curvature_continuous N H i x hx).sub
    (curvature_continuous N' H i x hx)).eventually_ne (sub_ne_zero.mpr he)
  obtain ⟨y,hy,hy',hne⟩ := (ha.and_eventually (((smooth_open h i).eventually_mem hx).and hc)).exists
  obtain ⟨m,hm,ho⟩ := (hr i y hy').1
  obtain ⟨A,hA,hp⟩ := (hr i y hy').2 m hm ho hn D F
  obtain ⟨B,hB,hq⟩ := (hr' i y hy').2 m hm ho hn D F
  apply hne
  apply sub_eq_zero.mpr
  apply ContinuousAlternatingMap.ext
  intro v
  rw [show v = ![v 0, v 1] by funext j; fin_cases j <;> rfl,
    N.curvature_apply i hy',N'.curvature_apply i hy']
  exact native_levi_eq N N' hy' (hN.1 i y hy') hy A B hA hB hp hq _ _

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
