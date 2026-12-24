import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientSmoothAffineModels
import Mathlib.RingTheory.Flat.Basic

/-! Finite coefficient subalgebras remain exhaustive after extension
along the actual flat ground algebra of an étale chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ActualFiniteCoefficientTensor

variable (K R : Type) [Field K] [CommRing R] [Algebra K R] [DecidableEq R] (w : Finset R)

abbrev base := affineFiniteCoefficientAlgebra K R w

abbrev next (s : Finset R) := affineFiniteCoefficientAlgebra K R (w ∪ s)

private theorem base_le_next (s : Finset R) : base K R w ≤ next K R w s :=
  Algebra.adjoin_mono (fun _ h ↦ Finset.mem_union_left _ h)

instance (s : Finset R) : Algebra (base K R w) (next K R w s) :=
  (Subalgebra.inclusion (base_le_next K R w s)).toRingHom.toAlgebra

private def nextInclusion (s : Finset R) : next K R w s →ₐ[base K R w] R where
  toRingHom := (next K R w s).val.toRingHom
  commutes' _ := rfl

variable (E : Type) [CommRing E] [Algebra (base K R w) E]

/-- Extend the actual finite coefficient inclusion with the same fixed
algebra. -/
def coefficientMap (s : Finset R) :
    next K R w s ⊗[base K R w] E →ₐ[base K R w] R ⊗[base K R w] E :=
  Algebra.TensorProduct.map (nextInclusion K R w s) (AlgHom.id _ _)

/-- For a flat ground algebra each finite stage still embeds in the
original scalar extension. -/
theorem coefficientMap_injective [Module.Flat (base K R w) E] (s : Finset R) :
    Function.Injective (coefficientMap K R w E s) := by
  exact Module.Flat.rTensor_preserves_injective_linearMap
    (M := E) (nextInclusion K R w s).toLinearMap Subtype.val_injective

/-- Every finite set of original tensors lies in the actual scalar
extension at a single enlargement of the original coefficient stage. -/
theorem coefficientMap_covers (s : Finset (R ⊗[base K R w] E)) :
    ∃ t : Finset R, ∀ x ∈ s, x ∈ (coefficientMap K R w E t).range := by
  classical
  have hEvery (x : R ⊗[base K R w] E) :
      ∃ t : Finset R, ∀ v : Finset R, t ⊆ v → x ∈ (coefficientMap K R w E v).range := by
    induction x using TensorProduct.inductionOn with
    | tmul r b =>
      refine ⟨{r}, fun v h ↦ ?_⟩
      have hr : r ∈ next K R w v :=
        Algebra.subset_adjoin (Finset.mem_union_right _ (h (Finset.mem_singleton_self r)))
      exact ⟨(⟨r, hr⟩ : next K R w v) ⊗ₜ[base K R w] b, rfl⟩
    | add x y hx hy =>
      obtain ⟨sx, hX⟩ := hx
      obtain ⟨sy, hY⟩ := hy
      refine ⟨sx ∪ sy, fun v h ↦ (coefficientMap K R w E v).range.add_mem ?_ ?_⟩
      · exact hX v (fun a ha ↦ h (Finset.mem_union_left _ ha))
      · exact hY v (fun a ha ↦ h (Finset.mem_union_right _ ha))
  let t := s.biUnion (fun x ↦ (hEvery x).choose)
  exact ⟨t, fun x hx ↦ (hEvery x).choose_spec t
    (fun a ha ↦ Finset.mem_biUnion.mpr ⟨x, hx, ha⟩)⟩

end WP.AlgebraicGeometry.MarkedCurves.ActualFiniteCoefficientTensor
