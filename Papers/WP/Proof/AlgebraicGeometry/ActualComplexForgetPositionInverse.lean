import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionDisk

/-! Analytic inversion at a regular complex disk parameter. -/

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

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Position

open Jet (D red)

theorem regular_inverse {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hn : deriv g 0 ≠ 0) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b (g 0) ∧ b (g 0) = 0 ∧
      g ∘ b =ᶠ[𝓝 (g 0)] id ∧ b ∘ g =ᶠ[𝓝 0] id := by
  let L := fderiv ℂ g 0
  have hs : Function.Surjective L := by
    intro z
    exact ⟨z / deriv g 0,(fderiv_eq_smul_deriv _).trans (div_mul_cancel₀ z hn)⟩
  have hi : Function.Injective L := LinearMap.injective_iff_surjective
    (f := L.toLinearMap) |>.mpr hs
  let l := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have ht : HasStrictFDerivAt g (l : ℂ →L[ℂ] ℂ) 0 := hg.hasStrictFDerivAt
  let p := ht.toOpenPartialHomeomorph g
  have h₀ : 0 ∈ p.source := ht.mem_toOpenPartialHomeomorph_source
  refine ⟨p.symm,p.analyticAt_symm' (i := l) h₀ hg rfl,p.left_inv h₀,?_,?_⟩
  · exact (p.open_target.eventually_mem (p.map_source h₀)).mono fun _ h => p.right_inv h
  exact (p.open_source.eventually_mem h₀).mono fun _ h => p.left_inv h

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
