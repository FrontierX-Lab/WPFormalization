import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! A finite family exhausts an orthogonal intersection when its
orthogonal detector has no remaining vector in that intersection. -/

noncomputable section
set_option autoImplicit false

open Set InnerProductSpace
open scoped InnerProductSpace

namespace WP.V5.Stage1.EisensteinResidualClassical

/-- If the finite residue span is contained in the residual eigenspace,
orthogonality to its generators detects any missing residual direction. -/
theorem eq_span_range_of_orthogonal_detector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} (v : Fin m → H) (e c : Submodule ℂ H)
    (hv : ∀ j, v j ∈ e ⊓ cᗮ)
    (hDetect : ∀ u ∈ e, (∀ j, ⟪v j, u⟫_ℂ = 0) → u ∈ c) :
    e ⊓ cᗮ = Submodule.span ℂ (range v) := by
  let W := Submodule.span ℂ (range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (finite_range _)
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hW : W ≤ e ⊓ cᗮ := Submodule.span_le.mpr (fun _ ⟨j, h⟩ => h ▸ hv j)
  refine le_antisymm (fun u hu => ?_) hW
  let p := W.starProjection u
  let r := u - p
  have hp : p ∈ W := W.starProjection_apply_mem u
  have hr : r ∈ e ⊓ cᗮ := (e ⊓ cᗮ).sub_mem hu (hW hp)
  have hOrth : r ∈ Wᗮ := W.sub_starProjection_mem_orthogonal u
  have hc : r ∈ c := hDetect r hr.1 (fun j => hOrth (v j) (Submodule.subset_span (mem_range_self j)))
  have hZero : r = 0 := inner_self_eq_zero.mp (hr.2 r hc)
  exact (sub_eq_zero.mp hZero).symm ▸ hp

end WP.V5.Stage1.EisensteinResidualClassical
