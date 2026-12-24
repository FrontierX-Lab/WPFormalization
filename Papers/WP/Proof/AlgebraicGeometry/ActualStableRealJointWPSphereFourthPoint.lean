import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniqueOverlap

/-! The actual fourth marking determines a smooth four-pointed curve. -/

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
namespace Sphere

open SmoothCurves
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "C₄" => StableMarkedCurveFamily G₀ 0 4
local notation "V" => Model (WP.dimension 0 4)
variable (C : C₄) [Smooth C.prestable.projection]
    (D : C₄) [Smooth D.prestable.projection]
    (i : Index (families h₄))
local notation "Y" q:max => Pieces.curve (domains h₄) i q

theorem same_fourth {w : ℂ} (h : marked h₄ (3 : Fin 4) = loc h₄ C false w)
    (k : marked h₄ (3 : Fin 4) = loc h₄ D false w) : Nonempty (C ⟶ D) := by
  let a := (frame h₄ C).trans (frame h₄ D).symm
  refine ⟨⟨a.iso, a.hom_over, fun j => ?_⟩⟩
  have he (j : Fin 3) : C.prestable.marks (three h₄ j) ≫ a.iso.hom =
      D.prestable.marks (three h₄ j) := a.marks j
  fin_cases j
  · exact he 0
  · exact he 1
  · exact he 2
  change (marked h₄ (C := C) 3).point ≫ a.iso.hom = (marked h₄ (C := D) 3).point
  rw [h, k]
  change _ ≫ (frame h₄ C).iso.hom ≫ (frame h₄ D).iso.inv = _
  rw [← Category.assoc, loc_apply]
  rfl

theorem fourth_affine {x : V} (hx : x ∈ valid h₄ i) :
    ∃ f : V → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x,
      ∃ _ : Smooth (Y y).prestable.projection,
        marked h₄ (3 : Fin 4) = loc h₄ (Y y) false (f y) := by
  let T := (domains h₄ i).coordinates
  let F := (domains h₄).family i
  let _ := (domains h₄ i).affine
  have h := hx.1
  have hs := hx.2
  rw [ContinuousLinearEquiv.apply_symm_apply] at h hs
  exact affine_family h₄ F.ground F.family T.point x (T.analytic _ h)
    ((T.isOpen.eventually_mem h).mono fun _ he => T.ground_eq he) hs 3 (by decide)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
