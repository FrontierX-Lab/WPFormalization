import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafRetained

/-! Motion of the fourth affine coordinate when only the extra mark changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open IsManifold
namespace Sphere

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "C₅" => StableMarkedCurveFamily K₀ 0 5
local notation "C₄" => StableMarkedCurveFamily K₀ 0 4
local notation "R₀" x:max => retainedCurve h₄ x
open Physical Pieces
open scoped Real

variable {C D : C₅} [Smooth C.prestable.projection] [Smooth D.prestable.projection]
    (a : R₀ C ⟶ R₀ D)
local notation "M" => Surface h₅ C
local notation "F₀" => loc h₅ C false
local notation "F₁" => loc h₅ D false
local notation "I₀" => loc h₅ C true
local notation "I₁" => loc h₅ D true

theorem fourth_ne_one {u : ℂ} (hu : marked h₅ (3 : Fin 5) = (F₀) u) : u ≠ 1 := by
  intro h
  rw [h, loc_one] at hu
  let o := IsLocalRing.closedPoint ℂ
  have hn : (3 : Fin 5) ≠ three h₅ 1 := by decide
  exact Set.disjoint_left.mp (C.prestable.disjoint hn) (Set.mem_range_self o)
    ⟨o, congrArg (fun p : M => p.point o) hu.symm⟩

theorem fourth_motion {u v w : ℂ} (hu : marked h₅ (3 : Fin 5) = (F₀) u)
    (hv : marked h₅ (3 : Fin 5) = (F₁) v)
    (hw : C.prestable.marks 0 ≫ a.iso.hom = ((F₁) w).point) :
    u - v = w * (u - 1) := by
  have h₀ : affineRead a false 0 = w := by
    apply loc_injective h₅ D false
    rw [affine_spec, loc_zero]
    exact Surface.ext hw
  have h₁ : affineRead a false 1 = 1 := by
    apply loc_injective h₅ D false
    rw [affine_spec, loc_one, loc_one]
    exact retained_marks a 0
  have h₂ : affineRead a false u = v := by
    apply loc_injective h₅ D false
    rw [affine_spec, ← hu, ← hv]
    exact retained_marks a 2
  have h := affine_line (affineRead a false) (affineRead a true)
    (affine_diff a) (infty_diff a) (infty_ne a) h₁ (infty_zero a) (infty_inversion a) u
  rw [h₀, h₂] at h
  linear_combination -h

theorem fourth_over {T : C₄} (f : R₀ C ⟶ T) (g : R₀ D ⟶ T)
    {u v w : ℂ} (hu : marked h₅ (3 : Fin 5) = (F₀) u)
    (hv : marked h₅ (3 : Fin 5) = (F₁) v)
    (hw : C.prestable.marks 0 ≫ f.iso.hom = ((F₁) w).point ≫ g.iso.hom) :
    u - v = w * (u - 1) := by
  apply fourth_motion (f ≫ Groupoid.inv g) hu hv
  change C.prestable.marks 0 ≫ f.iso.hom ≫ g.iso.inv = _
  rw [← Category.assoc, hw, Category.assoc, g.iso.hom_inv_id]
  exact Category.comp_id _

end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
