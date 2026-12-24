import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNMeasurable

/-! Passing from smooth marked curves to the physical quotient, with their true isotropy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


open Pieces

structure Identification (g : ℕ) (C : BorderedWP.InversePrecompositionAction P L M) where
  proj : ∀ Y : Object g n, Smooth Y.prestable.projection → BorderedWP.Moduli P L
  classify : ∀ (Y Z) (h k), proj Y h = proj Z k ↔ Nonempty (Y ⟶ Z)
  realize : ∀ x, ∃ (Y : Object g n) (h : Smooth Y.prestable.projection),
    proj Y h = BorderedWP.forgetMarking P L x ∧
      Nonempty (BorderedWP.actualStabilizer P L C x ≃ (Y ⟶ Y))

namespace Identification

variable (J : Identification g C)

open scoped Classical in
def point (i : Index (families hr)) (y : V) : BorderedWP.Moduli P L :=
  if h : y ∈ smoothOpen hr i then
    J.proj ((domains hr).curve i (complexify _ y)) h.2
  else BorderedWP.forgetMarking P L (O.centre 0)

theorem point_eq {i : Index (families hr)} {y : V} (h : y ∈ smoothOpen hr i) :
    J.point hr F O i y = J.proj ((domains hr).curve i (complexify _ y)) h.2 := by
  rw [point,dite_eq_left h]

theorem point_off {i : Index (families hr)} {y : V} (h : y ∉ smoothOpen hr i) :
    J.point hr F O i y = BorderedWP.forgetMarking P L (O.centre 0) := by
  rw [point,dite_eq_right h]

variable {m : ℕ} (W : (domains hr).FiniteCover m)

def points (i : Fin m) := J.point hr F O (W.piece i).target

theorem classified : Classifies hr (C := C) W (J.points hr F O W)
    (fun i => smoothPart hr (W.piece i)) := by
  intro x
  obtain ⟨Y,hY,hx,he⟩ := J.realize x
  refine ⟨Y,he,?_⟩
  intro i y hy
  let k := (W.piece i).target
  let Z := (domains hr).curve k (complexify _ y)
  constructor
  · rintro ⟨b⟩
    have hz : Smooth Z.prestable.projection := by
      rw [← (Groupoid.inv b).hom_over]
      change Smooth ((Groupoid.inv b).iso.hom ≫ Y.prestable.projection)
      infer_instance
    have ho : y ∈ smoothOpen hr k := ⟨(W.piece i).inside hy,hz⟩
    refine ⟨⟨hy,ho⟩,?_⟩
    rw [points,J.point_eq hr F O ho,← hx]
    exact ((J.classify Y Z hY hz).mpr ⟨b⟩).symm
  · rintro ⟨hm,h⟩
    rw [points,J.point_eq hr F O hm.2,← hx] at h
    exact (J.classify Y Z hY hm.2.2).mp h.symm

end Identification

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
