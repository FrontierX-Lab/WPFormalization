import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreFirstThree

/-! Scalar pullback through a nonconstant cotangent section. -/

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

open WP.Geometry.Cohomology Physical Pieces
open WP.Geometry.Prestable
namespace Sphere

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "V₅" => Model (WP.dimension 0 5)
local notation "C₅" => StableMarkedCurveFamily G₀ 0 5
variable (C : C₅) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve h₄ x

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

open WP.Geometry.ModuleHomSheaf.UnitPullback

theorem coefficient_pull {S T : Scheme.{0}} {M : S.Modules} {N : T.Modules}
    (w : T ⟶ S) (a : unit S ⟶ M) (b : unit S ≅ M) (a' : unit T ⟶ N) (b' : unit T ≅ N)
    (f : (Scheme.Modules.pullback w).obj M ⟶ N)
    (ha : sectionImage w a ≫ f = a') (hb : sectionImage w b.hom ≫ f = b'.hom) :
    w.appTop (unitCoefficient (a ≫ b.inv)) = unitCoefficient (a' ≫ b'.inv) := by
  rw [← unitCoefficient_pull]
  apply congrArg unitCoefficient
  apply (cancel_mono b'.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hb, ← ha]
  change (unitPullbackIso w).inv ≫ (Scheme.Modules.pullback w).map (a ≫ b.inv) ≫
    (unitPullbackIso w).hom ≫ (unitPullbackIso w).inv ≫
      (Scheme.Modules.pullback w).map b.hom ≫ f = _
  rw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
