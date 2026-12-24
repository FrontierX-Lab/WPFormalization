import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereGerms

/-! A genuine fourth-mark motion with fixed support and holomorphic germs at every puncture. -/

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

local notation "h₄" => (by decide : 2 < 2 * 0 + 4)
local notation "R" => StableMarkedCurveFamily G₀ 0 4
variable (C D : R) [Smooth C.prestable.projection] [Smooth D.prestable.projection]

theorem fourth (a : ℂ) (ha : marked h₄ (3 : Fin 4) = loc h₄ C false a) :
    a ≠ 0 ∧ a ≠ 1 := by
  have ne (j : Fin 3) : marked h₄ (C := C) (3 : Fin 4) ≠ marked h₄ (three h₄ j) := by
    intro he
    have hd : (3 : Fin 4) ≠ three h₄ j := by fin_cases j <;> decide
    have he' := congrArg Surface.point he
    let t := IsLocalRing.closedPoint ℂ
    exact Set.disjoint_left.mp (C.prestable.disjoint hd) (Set.mem_range_self t)
      ⟨t, congrArg (fun s : G₀ ⟶ C.prestable.curve => s t) he'.symm⟩
  constructor
  · rintro rfl
    exact ne 0 (ha.trans (loc_zero h₄ C))
  · rintro rfl
    exact ne 1 (ha.trans (loc_one h₄ C))

theorem move_four (a t : ℂ) (ha : marked h₄ (3 : Fin 4) = loc h₄ C false a)
    (hb : marked h₄ (3 : Fin 4) = loc h₄ D false (a + t))
    (χ : ContDiffBump a) (h₀ : ∀ᶠ z in 𝓝 (0 : ℂ), χ z = 0)
    (h₁ : ∀ᶠ z in 𝓝 (1 : ℂ), χ z = 0) (h₂ : ∀ᶠ z in 𝓝 a, χ z = 1)
    (e : ℂ ≃ₜ ℂ) (he : ∀ z, e z = z + χ z • t) :
    ∃ H : Surface h₄ C ≃ₜ Surface h₄ D,
      (∀ z, H (loc h₄ C false z) = loc h₄ D false (z + χ z • t)) ∧
      ∀ j, H (marked h₄ j) = marked h₄ j ∧
        ∀ᶠ x in 𝓝 (marked h₄ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
  obtain ⟨H, hi, h⟩ := extend_plane h₄ C D e
  refine ⟨H, fun z => by rw [h, he], ?_⟩
  have fixed (z : ℂ) (hz : ∀ᶠ w in 𝓝 z, χ w = 0) :
      H (loc h₄ C false z) = loc h₄ D false z ∧
        ∀ᶠ x in 𝓝 (loc h₄ C false z), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
    refine ⟨by rw [h, he, hz.self_of_nhds, zero_smul, add_zero], ?_⟩
    apply translation_germ h₄ C D H e h z 0
    filter_upwards [hz] with w hw
    rw [he, hw, zero_smul]
  intro j
  fin_cases j
  · change H (marked h₄ (three h₄ 0)) = marked h₄ (three h₄ 0) ∧
      ∀ᶠ x in 𝓝 (marked h₄ (three h₄ 0)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x
    rw [← loc_zero, ← loc_zero]
    exact fixed _ h₀
  · change H (marked h₄ (three h₄ 1)) = marked h₄ (three h₄ 1) ∧
      ∀ᶠ x in 𝓝 (marked h₄ (three h₄ 1)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x
    rw [← loc_one, ← loc_one]
    exact fixed _ h₁
  · change H (marked h₄ (three h₄ 2)) = marked h₄ (three h₄ 2) ∧
      ∀ᶠ x in 𝓝 (marked h₄ (three h₄ 2)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x
    rw [← loc_infty, ← loc_infty]
    refine ⟨hi, infinity_germ h₄ C D H e h hi _ χ.hasCompactSupport ?_⟩
    intro z hz
    rw [he, image_eq_zero_of_notMem_tsupport hz, zero_smul, add_zero]
  · change H (marked h₄ (3 : Fin 4)) = marked h₄ (3 : Fin 4) ∧
      ∀ᶠ x in 𝓝 (marked h₄ (3 : Fin 4)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x
    rw [ha, hb]
    refine ⟨by rw [h, he, h₂.self_of_nhds, one_smul], ?_⟩
    apply translation_germ h₄ C D H e h a t
    filter_upwards [h₂] with w hw
    rw [he, hw, one_smul]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
