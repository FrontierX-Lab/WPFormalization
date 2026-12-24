import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFiniteBump

/-! A finite affine displacement extends to the sphere with all marked germs. -/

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


variable {n : ℕ}
local notation "Iₙ" => Fin (n - 3)


def freeMark (i : Iₙ) : Fin n := ⟨i.val + 3, by omega⟩

theorem freeMark_injective : Function.Injective (freeMark (n := n)) := by
  intro i j h
  have he := congrArg Fin.val h
  exact Fin.ext (Nat.add_right_cancel he)

variable (hr : 2 < 2 * 0 + n)
variable (C D : StableMarkedCurveFamily G₀ 0 n) [Smooth C.prestable.projection] [Smooth
  D.prestable.projection]
theorem free_ne (i : Iₙ) (j : Fin 3) : freeMark i ≠ three hr j := by
  intro h
  have he : i.val + 3 = j.val := congrArg Fin.val h
  omega

omit [Smooth C.prestable.projection] in
theorem marked_ne (i j : Fin n) (h : i ≠ j) : marked hr (C := C) i ≠ marked hr j := by
  intro he
  have he' := congrArg Surface.point he
  let t := IsLocalRing.closedPoint ℂ
  exact Set.disjoint_left.mp (C.prestable.disjoint h) (Set.mem_range_self t)
    ⟨t, congrArg (fun s : G₀ ⟶ C.prestable.curve => s t) he'.symm⟩

theorem marks_apart {a : Iₙ → ℂ}
    (ha : ∀ j, marked hr (freeMark j) = loc hr C false (a j)) :
    (∀ i, a i ≠ 0) ∧ (∀ i, a i ≠ 1) ∧ Function.Injective a := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    apply marked_ne hr C _ _ (free_ne hr i 0)
    rw [ha, h, loc_zero]
  · intro i h
    apply marked_ne hr C _ _ (free_ne hr i 1)
    rw [ha, h, loc_one]
  intro i j h
  by_contra hne
  apply marked_ne hr C _ _ (freeMark_injective.ne hne)
  rw [ha, ha, h]

theorem move_several {a t : Iₙ → ℂ} {Φ : Iₙ → ℂ → ℂ}
    (ha : ∀ j, marked hr (freeMark j) = loc hr C false (a j))
    (ht : ∀ j, marked hr (freeMark j) = loc hr D false (a j + t j))
    (hs : ∀ i, HasCompactSupport (Φ i))
    (h₀ : ∀ i, Φ i =ᶠ[𝓝 0] 0) (h₁ : ∀ i, Φ i =ᶠ[𝓝 1] 0)
    (hA : ∀ i, Φ i =ᶠ[𝓝 (a i)] 1)
    (hd : ∀ i j, i ≠ j → ∀ w, Φ i =ᶠ[𝓝 w] 0 ∨ Φ j =ᶠ[𝓝 w] 0)
    (e : ℂ ≃ₜ ℂ) (he : ∀ w, e w = w + finitePatches Φ t w) :
    ∃ H : Surface hr C ≃ₜ Surface hr D,
      (∀ w, H (loc hr C false w) = loc hr D false (w + finitePatches Φ t w)) ∧
      ∀ j, H (marked hr j) = marked hr j ∧
        ∀ᶠ p in 𝓝 (marked hr j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H p := by
  obtain ⟨H, hi, h⟩ := extend_plane hr C D e
  refine ⟨H, fun z => by rw [h, he], ?_⟩
  have moved (z v : ℂ) (hz : ∀ᶠ w in 𝓝 z, finitePatches Φ t w = v) :
      H (loc hr C false z) = loc hr D false (z + v) ∧
        ∀ᶠ x in 𝓝 (loc hr C false z), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H x := by
    refine ⟨by rw [h, he, hz.self_of_nhds], ?_⟩
    apply translation_germ hr C D H e h z v
    filter_upwards [hz] with w hw
    rw [he, hw]
  intro j
  by_cases hj : j.val < 3
  · let k : Fin 3 := ⟨j.val, hj⟩
    have hq : j = three hr k := rfl
    rw [hq]
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with hk | hk | hk <;> rw [hk]
    · rw [← loc_zero, ← loc_zero]
      simpa only [add_zero] using moved 0 0 (finite_off h₀ t)
    · rw [← loc_one, ← loc_one]
      simpa only [add_zero] using moved 1 0 (finite_off h₁ t)
    rw [← loc_infty, ← loc_infty]
    have hk : IsCompact (⋃ i, tsupport (Φ i)) := isCompact_iUnion fun i => hs i
    refine ⟨hi, infinity_germ hr C D H e h hi _ hk ?_⟩
    intro z hz
    have hp (i) : Φ i =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h => hz (Set.mem_iUnion.mpr ⟨i, h⟩)
    rw [he, (finite_off hp t).self_of_nhds, Pi.zero_apply, add_zero]
  let i : Iₙ := ⟨j.val - 3, by omega⟩
  have hq : j = freeMark i := Fin.ext (by change j.val = j.val - 3 + 3; omega)
  rw [hq, ha, ht]
  apply moved
  have hp (k : Iₙ) (hne : k ≠ i) : Φ k =ᶠ[𝓝 (a i)] 0 := by
    apply (hd k i hne (a i)).resolve_right
    intro hn
    exact one_ne_zero ((hA i).self_of_nhds.symm.trans hn.self_of_nhds : (1 : ℂ) = 0)
  filter_upwards [finite_single i hp t, hA i] with w hw hw'
  exact hw.trans (by rw [hw', Pi.one_apply, mul_one])

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
