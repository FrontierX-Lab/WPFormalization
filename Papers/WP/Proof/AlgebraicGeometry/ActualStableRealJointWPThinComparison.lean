import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinCore

/-! Every point of a smooth marked comparison has the corresponding actual source orbit. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]

open Extension
open ComplexEtale.Sheet
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion

open StableMarkedFamilyOver Brody
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "P" => domains hr
local notation "Q" => source hr
local notation "I₀" => Index (families hr)
local notation "I₁" => Index (families (stable_succ hr))
local notation "U₀" => Model (WP.dimension g n)
local notation "U₁" => Model (WP.dimension g (n + 1))
local notation "F" => forget hr
variable (j : Index (families hr))
local notation "G" => StableMarkedFamilyOver.family ((domains hr).family j)
local notation "s₀" => (P j).coordinates.point
local notation "π₀" => (G).prestable.projection
local notation "O₁" => (source hr).Orbits

variable {R} {x : Model (WP.dimension g n)}

def comparison (e : R ⟶ (P).curve j x) : Over R (G) (s₀ x) where
  u := e.iso.hom ≫ pullback.fst π₀ (s₀ x)
  cart := by
    have h : IsPullback e.iso.hom R.prestable.projection
        ((P).curve j x).prestable.projection (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨e.hom_over.trans (Category.comp_id _).symm⟩
    have h' := h.paste_horiz (IsPullback.of_hasPullback π₀ (s₀ x))
    rw [Category.id_comp] at h'
    exact h'
  mark i := by
    rw [← Category.assoc,e.marks]
    exact cartesianMarks_fst _ _ _ (G).prestable.section_eq i

theorem site_footprint (e : R ⟶ (P).curve j x) (a : Surface hr R) :
    Footprint j (site R a) x (a.point ≫ (comparison j e).u) := by
  let D := (centered_patch R a).choose
  have hd : D.disk.point 0 = a.point := (centered_patch R a).choose_spec
  have h₀ : (0 : ℂ) ∈ closedBall 0 D.disk.r := mem_closedBall_self D.disk.pos.le
  let u := eqToHom (congrArg ((P).curve ((F).onIndex D.i)) (D.projects 0 h₀)) ≫ D.u
  have hu : ((F).fixed D.i (D.lands 0) u).point = a.point := (D.position 0 h₀).trans hd
  have hw : ((F).fixed D.i (D.lands 0) (u ≫ e)).point = a.point ≫ e.iso.hom := by
    rw [← hu,(F).fixed_change D.i (D.lands 0) (u ≫ e),(F).fixed_change D.i (D.lands 0) u]
    change _ ≫ u.iso.hom ≫ e.iso.hom = _
    rw [Category.assoc]
  refine ⟨D.i,D.a 0,D.lands 0,u ≫ e,rfl,?_⟩
  rw [hw,Category.assoc]
  rfl

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
