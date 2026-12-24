import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereDisjoint

/-! The extension of a disjoint motion has translation germs at all five punctures. -/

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


open WP.Analysis.PlanarRegularity.Beltrami

local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "R" => StableMarkedCurveFamily G₀ 0 5

variable (C D : R) [Smooth C.prestable.projection] [Smooth D.prestable.projection]

theorem positions {a b : ℂ}
    (ha : marked h₅ (3 : Fin 5) = loc h₅ C false a)
    (hb : marked h₅ (4 : Fin 5) = loc h₅ C false b) :
    a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b := by
  have ne (i j : Fin 5) (h : i ≠ j) : marked h₅ (C := C) i ≠ marked h₅ j := by
    intro he
    have he' := congrArg Surface.point he
    let t := IsLocalRing.closedPoint ℂ
    exact Set.disjoint_left.mp (C.prestable.disjoint h) (Set.mem_range_self t)
      ⟨t, congrArg (fun s : G₀ ⟶ C.prestable.curve => s t) he'.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact ne 3 (three h₅ 0) (by decide) (ha.trans (loc_zero h₅ C))
  · rintro rfl
    exact ne 3 (three h₅ 1) (by decide) (ha.trans (loc_one h₅ C))
  · rintro rfl
    exact ne 4 (three h₅ 0) (by decide) (hb.trans (loc_zero h₅ C))
  · rintro rfl
    exact ne 4 (three h₅ 1) (by decide) (hb.trans (loc_one h₅ C))
  rintro rfl
  exact ne 3 4 (by decide) (ha.trans hb.symm)

theorem move_pair {a b t u : ℂ}
    (ha : marked h₅ (3 : Fin 5) = loc h₅ C false a)
    (hb : marked h₅ (4 : Fin 5) = loc h₅ C false b)
    (ht : marked h₅ (3 : Fin 5) = loc h₅ D false (a + t))
    (hu : marked h₅ (4 : Fin 5) = loc h₅ D false (b + u))
    {φ ψ : ℂ → ℂ} (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ)
    (h₀ : patches φ ψ t u =ᶠ[𝓝 0] 0) (h₁ : patches φ ψ t u =ᶠ[𝓝 1] 0)
    (h₂ : ∀ᶠ z in 𝓝 a, patches φ ψ t u z = t)
    (h₃ : ∀ᶠ z in 𝓝 b, patches φ ψ t u z = u)
    (e : ℂ ≃ₜ ℂ) (he : ∀ z, e z = z + patches φ ψ t u z) :
    ∃ H : Surface h₅ C ≃ₜ Surface h₅ D,
      (∀ z, H (loc h₅ C false z) = loc h₅ D false (z + patches φ ψ t u z)) ∧
      ∀ j, H (marked h₅ j) = marked h₅ j ∧
        ∀ᶠ x in 𝓝 (marked h₅ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
  obtain ⟨H, hi, h⟩ := extend_plane h₅ C D e
  refine ⟨H, fun z => by rw [h, he], ?_⟩
  have moved (z v : ℂ) (hz : ∀ᶠ w in 𝓝 z, patches φ ψ t u w = v) :
      H (loc h₅ C false z) = loc h₅ D false (z + v) ∧
        ∀ᶠ x in 𝓝 (loc h₅ C false z), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
    refine ⟨by rw [h, he, hz.self_of_nhds], ?_⟩
    apply translation_germ h₅ C D H e h z v
    filter_upwards [hz] with w hw
    rw [he, hw]
  intro j
  fin_cases j
  · change H (marked h₅ (three h₅ 0)) = marked h₅ (three h₅ 0) ∧
      ∀ᶠ x in 𝓝 (marked h₅ (three h₅ 0)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x
    rw [← loc_zero, ← loc_zero]
    simpa only [add_zero] using moved 0 0 h₀
  · change H (marked h₅ (three h₅ 1)) = marked h₅ (three h₅ 1) ∧
      ∀ᶠ x in 𝓝 (marked h₅ (three h₅ 1)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x
    rw [← loc_one, ← loc_one]
    simpa only [add_zero] using moved 1 0 h₁
  · change H (marked h₅ (three h₅ 2)) = marked h₅ (three h₅ 2) ∧
      ∀ᶠ x in 𝓝 (marked h₅ (three h₅ 2)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x
    rw [← loc_infty, ← loc_infty]
    refine ⟨hi, infinity_germ h₅ C D H e h hi _
      ((show IsCompact (tsupport φ) from hφ).union hψ) ?_⟩
    intro z hz
    have hφ' : z ∉ tsupport φ := fun h => hz (.inl h)
    have hψ' : z ∉ tsupport ψ := fun h => hz (.inr h)
    simp [he, patches, image_eq_zero_of_notMem_tsupport hφ',
      image_eq_zero_of_notMem_tsupport hψ']
  · change H (marked h₅ (3 : Fin 5)) = marked h₅ (3 : Fin 5) ∧
      ∀ᶠ x in 𝓝 (marked h₅ (3 : Fin 5)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x
    rw [ha, ht]
    exact moved a t h₂
  change H (marked h₅ (4 : Fin 5)) = marked h₅ (4 : Fin 5) ∧
    ∀ᶠ x in 𝓝 (marked h₅ (4 : Fin 5)), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x
  rw [hb, hu]
  exact moved b u h₃

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
