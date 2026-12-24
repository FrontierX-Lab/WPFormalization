import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRelative

/-! The relative coordinate pulls back to the unique normalized coordinate on every smooth fibre. -/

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

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n)

namespace Sphere

variable {S : Scheme.{0}} (p : S ⟶ G₀) (F : StableMarkedCurveFamily S 0 n)
local notation "axis" => lineStructureMorphism ℂ

theorem frame_pull (C : StableMarkedCurveFamily G₀ 0 n) [Smooth C.prestable.projection]
    (x : G₀ ⟶ S) (hx : x ≫ p = 𝟙 _) (f : C.prestable.curve ⟶ F.prestable.curve)
    (hf : IsPullback f C.prestable.projection F.prestable.projection x)
    (hm : ∀ j, C.prestable.marks j ≫ f = x ≫ F.prestable.marks j)
    (a : F.prestable.curve ⟶ projectiveLine ℂ)
    (ha : IsPullback a F.prestable.projection axis p)
    (hb : ∀ j, F.prestable.marks (three hr j) ≫ a = p ≫ specialPoint ℂ j) :
    (frame hr C).iso.hom = f ≫ a := by
  have h := hf.paste_horiz ha
  rw [hx] at h
  let _ := h.isIso_fst_of_isIso (by infer_instance)
  let b : MarkedFamilyIso C.prestable.projection axis
      (fun j => C.prestable.marks (three hr j)) (specialPoint ℂ) :=
    ⟨asIso (f ≫ a), h.w.trans (Category.comp_id _), fun j => by
      change _ ≫ f ≫ a = _
      rw [← Category.assoc, hm, Category.assoc, hb, ← Category.assoc, hx, Category.id_comp]⟩
  rw [← frame_unique hr C b]
  rfl

theorem mark_value (C : StableMarkedCurveFamily G₀ 0 n) [Smooth C.prestable.projection]
    (j : Fin n) (z : ℂ) :
    C.prestable.marks j ≫ (frame hr C).iso.hom = ev z ≫ linePolynomialChart ℂ false ↔
      marked hr j = loc hr C false z := by
  constructor
  · intro h
    apply Surface.ext
    change C.prestable.marks j = ev z ≫ linePolynomialChart ℂ false ≫ (frame hr C).iso.inv
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro h
    change (marked hr (C := C) j).point ≫ (frame hr C).iso.hom = _
    rw [h, loc_apply]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
