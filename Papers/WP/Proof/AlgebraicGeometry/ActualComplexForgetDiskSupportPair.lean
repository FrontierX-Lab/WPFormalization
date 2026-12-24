import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFamilyCover

/-! A fibrewise neighbourhood on compact supports gives one neighbourhood of the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

namespace Fibre

theorem support_pair {d : ℕ} {x : Model d} {A B : Set (Model d × ℂ)}
    (ha : IsCompact A) (hb : IsCompact B) (G : (Model d × ℂ) × (Model d × ℂ) → Prop)
    (h : ∀ z t, (x, z) ∈ A → (x, t) ∈ B → ∀ᶠ p in 𝓝 ((x, z), (x, t)), G p) :
    ∀ᶠ y in 𝓝 x, ∀ z t, (y, z) ∈ A → (y, t) ∈ B → G ((y, z), (y, t)) := by
  classical
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hn
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  simp only [not_forall] at hh
  let f := fun y => Classical.epsilon (fun u : ℂ × ℂ =>
    (y, u.1) ∈ A ∧ (y, u.2) ∈ B ∧ ¬ G ((y, u.1), (y, u.2)))
  have hf : ∀ᶠ y in (l : Filter (Model d)), (y, (f y).1) ∈ A ∧
      (y, (f y).2) ∈ B ∧ ¬ G ((y, (f y).1), (y, (f y).2)) := by
    filter_upwards [hh] with y hy
    obtain ⟨z,t,hz,ht,hg⟩ := hy
    exact Classical.epsilon_spec (show ∃ u : ℂ × ℂ, (y, u.1) ∈ A ∧
      (y, u.2) ∈ B ∧ ¬ G ((y, u.1), (y, u.2)) from ⟨⟨z,t⟩,hz,ht,hg⟩)
  obtain ⟨⟨u,z⟩,hz,hu⟩ := ultralimit_of_mem (f := fun y => (y, (f y).1))
    ha (hf.mono fun _ h => h.1)
  obtain ⟨⟨v,t⟩,ht,hv⟩ := ultralimit_of_mem (f := fun y => (y, (f y).2))
    hb (hf.mono fun _ h => h.2.1)
  have hid : Tendsto id l (𝓝 x) := tendsto_id.mono_left hl
  have hu₀ : Tendsto id l (𝓝 u) := (continuous_fst.tendsto (u, z)).comp hu
  obtain rfl : u = x := tendsto_nhds_unique hu₀ hid
  have hv₀ : Tendsto id l (𝓝 v) := (continuous_fst.tendsto (v, t)).comp hv
  obtain rfl : v = u := tendsto_nhds_unique hv₀ hid
  obtain ⟨y,hy,hy'⟩ := (hf.and ((hu.prodMk_nhds hv).eventually (h z t hz ht))).exists
  exact hy.2.2 hy'

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
