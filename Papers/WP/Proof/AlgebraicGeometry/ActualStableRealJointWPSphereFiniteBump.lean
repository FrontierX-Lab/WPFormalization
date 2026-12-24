import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiFiniteDensity

/-! Simultaneous plane motions preserving the first three punctures. -/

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


variable {ι : Type} {Φ : ι → ℂ → ℂ}

theorem separate_bumps [Finite ι] {a : ι → ℂ} (h₀ : ∀ i, a i ≠ 0) (h₁ : ∀ i, a i ≠ 1)
    (hi : Function.Injective a) :
    ∃ Φ : ι → ℂ → ℂ, (∀ i, HasCompactSupport (Φ i)) ∧ (∀ i, ContDiff ℝ 1 (Φ i)) ∧
      (∀ i, Φ i =ᶠ[𝓝 0] 0) ∧ (∀ i, Φ i =ᶠ[𝓝 1] 0) ∧ (∀ i, Φ i =ᶠ[𝓝 (a i)] 1) ∧
      (∀ i j, i ≠ j → ∀ w, Φ i =ᶠ[𝓝 w] 0 ∨ Φ j =ᶠ[𝓝 w] 0) ∧
      ∀ i, ∀ᶠ t : ℂ in 𝓝 0, ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + t * Φ i z := by
  have hc : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j, i ≠ j → r < dist (a i) (a j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    exact (show ∀ᶠ r in 𝓝 (0:ℝ), r < dist (a i) (a j) from gt_mem_nhds (dist_pos.mpr (hi.ne
      h))).mono fun _ h _ => h
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hc
  let δ := r / 2
  have hp : 0 < δ := half_pos hr
  have hs : ∀ i j, i ≠ j → δ < dist (a i) (a j) :=
    h (mem_ball_zero_iff.mpr (by rw [Real.norm_of_nonneg hp.le]; exact half_lt_self hr))
  have hd (i) : dist (a i) (a i + (δ : ℂ)) = δ := by
    rw [dist_eq_norm, ← sub_sub, sub_self, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hp.le]
  choose Φ hφ hχ hZ hO hA hfar ht using fun i =>
    local_displacement (h₀ i) (h₁ i) (dist_pos.mp (by rw [hd]; exact hp))
  refine ⟨Φ, hφ, hχ, hZ, hO, hA, ?_, ht⟩
  intro i j hij w
  by_cases hw : δ / 2 ≤ dist w (a i)
  · exact Or.inl (hfar i w (by rw [hd]; exact hw))
  apply Or.inr
  apply hfar
  rw [hd]
  linarith [dist_triangle_left (a i) (a j) w, hs i j hij]

theorem finite_motion [Fintype ι] {t : ι → ℂ}
    (hs : ∀ i j, i ≠ j → ∀ w, Φ i =ᶠ[𝓝 w] 0 ∨ Φ j =ᶠ[𝓝 w] 0)
    (ht : ∀ i, ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + t i * Φ i z) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + finitePatches Φ t z := by
  classical
  have h (s : Finset ι) : ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = z + ∑ i ∈ s, t i * Φ i z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _, fun z => by simp⟩
    | @insert i s hi ih =>
      let g := fun z => ∑ j ∈ s, t j * Φ j z
      have hsep (w : ℂ) : Φ i =ᶠ[𝓝 w] 0 ∨ g =ᶠ[𝓝 w] 0 := by
        by_cases hh : Φ i =ᶠ[𝓝 w] 0
        · exact Or.inl hh
        apply Or.inr
        have hh' : ∀ᶠ z in 𝓝 w, ∀ j ∈ s, Φ j z = 0 := by
          refine (eventually_all_finite s.finite_toSet).mpr fun j hj => ?_
          exact (hs i j (fun e => hi (e.symm ▸ hj)) w).resolve_left hh
        filter_upwards [hh'] with z hz
        exact Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
      obtain ⟨e, he⟩ := ih
      have hh : ∀ z, e z = z + (1 : ℂ) * g z := fun z => by rw [one_mul]; exact he z
      obtain ⟨e', he'⟩ := disjoint_motion hsep (ht i) ⟨e, hh⟩
      exact ⟨e', fun z => by rw [he', Finset.sum_insert hi, patches, one_mul]⟩
  exact h Finset.univ

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
