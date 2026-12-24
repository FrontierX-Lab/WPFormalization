import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskNearbyWeights

/-! Use compact support to test a statement over neighbouring slices. -/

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

theorem support_slice {d : ℕ} {x : Model d} {A : Set (Model d × ℂ)}
    (ha : IsCompact A) (G : Model d × ℂ → Prop)
    (h : ∀ z, (x, z) ∈ A → ∀ᶠ p in 𝓝 (x, z), G p) :
    ∀ᶠ y in 𝓝 x, ∀ z, (y, z) ∈ A → G (y, z) := by
  have hs := support_pair (x := x) ha ha (G ∘ Prod.fst)
    (fun z t hz _ => (continuous_fst.tendsto ((x, z), (x, t))).eventually (h z hz))
  exact hs.mono fun _ hy z hz => hy z z hz hz

theorem support_intersection {d : ℕ} {x : Model d} {A B : Set (Model d × ℂ)}
    (ha : IsCompact A) (hb : IsClosed B) (G : Model d × ℂ → Prop)
    (h : ∀ z, (x, z) ∈ A → (x, z) ∈ B → ∀ᶠ p in 𝓝 (x, z), G p) :
    ∀ᶠ y in 𝓝 x, ∀ z, (y, z) ∈ A → (y, z) ∈ B → G (y, z) := by
  have hs := support_slice (x := x) (ha.inter_right hb) G
    (fun z hz => h z hz.1 hz.2)
  exact hs.mono fun _ hy z hz ht => hy z ⟨hz,ht⟩

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
