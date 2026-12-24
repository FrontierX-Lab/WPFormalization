import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalArrows
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSmoothManyMarksDiagonal

/-! Distinct analytic points give disjoint sections of the same smooth algebraic curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

variable {g m : ℕ} (r : 2 < 2 * g + m) (B : StableMarkedCurveFamily G₀ g m)

theorem disjoint_points {x y : Surface r B} (hne : x ≠ y) :
    Disjoint (Set.range x.point) (Set.range y.point) := by
  let p := B.prestable.projection
  let _ : IsProper p := B.prestable.proper
  let _ : IsClosedImmersion x.point := isClosedImmersion_of_comp_eq_id p _ x.ground
  let _ : IsClosedImmersion y.point := isClosedImmersion_of_comp_eq_id p _ y.ground
  let _ : Subsingleton ↥G₀ :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField ℂ)
  apply Set.disjoint_left.mpr
  rintro z ⟨u, rfl⟩ hy
  have h : Set.range x.point ⊆ Set.range y.point := by
    rintro _ ⟨v, rfl⟩
    rw [show v = u from Subsingleton.elim _ _]
    exact hy
  obtain ⟨a, ha⟩ := reducedClosedImmersion_exists_lift_of_range_subset x.point y.point h
  have he : a = 𝟙 G₀ := by
    have h' := congrArg (fun b => b ≫ B.prestable.projection) ha
    simpa only [Category.assoc, y.ground, x.ground, Category.comp_id] using h'
  rw [he, Category.id_comp] at ha
  exact hne (Surface.ext ha.symm)

variable [Smooth B.prestable.projection]

def reorderPrestable {n : ℕ} (s : Fin n → Surface r B) (hs : Function.Injective s) :
    PointedPrestableFamily G₀ g n where
  curve := B.prestable.curve
  projection := B.prestable.projection
  proper := B.prestable.proper
  flat := B.prestable.flat
  lfp := B.prestable.lfp
  connected := B.prestable.connected
  reduced := B.prestable.reduced
  geometricFibres := B.prestable.geometricFibres
  marks i := (s i).point
  section_eq i := (s i).ground
  disjoint := fun {_ _} h => disjoint_points r B (hs.ne h)
  smoothMarks i := {
    U := B.prestable.curve
    j := 𝟙 _
    sectionLift := (s i).point
    factor := Category.comp_id _
    smooth := by rw [Category.id_comp]; infer_instance }

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
