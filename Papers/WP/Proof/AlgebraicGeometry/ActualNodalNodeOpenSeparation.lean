import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingNode
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveAffineCoverContainingComplement

/-! Separating a prescribed node by two affine opens with smooth overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.Independent


theorem avoid {R : Type} [CommRing R] (U : Set (PrimeSpectrum R)) (ho : IsOpen U)
    (S : Set (PrimeSpectrum R)) (hf : S.Finite) (hs : S ⊆ U) :
    ∃ a : R, S ⊆ (PrimeSpectrum.basicOpen a : Set _) ∧
      (PrimeSpectrum.basicOpen a : Set _) ⊆ U := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨p,_⟩ := h
    let I := PrimeSpectrum.vanishingIdeal Uᶜ
    have hn : ¬ ∃ x ∈ S, I ≤ x.asIdeal := by
      rintro ⟨x,hx,h'⟩
      have he := (PrimeSpectrum.mem_zeroLocus x (I : Set R)).mpr h'
      unfold I at he
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        ho.isClosed_compl.closure_eq] at he
      exact he (hs hx)
    have he := (Ideal.subset_union_prime_finite hf (f := fun x => x.asIdeal) p p
      (fun x _ _ _ => x.isPrime) (I := I)).not.mpr hn
    obtain ⟨a,ha,h'⟩ := Set.not_subset.mp he
    refine ⟨a,fun x hx hax => h' (Set.mem_iUnion₂.mpr ⟨x,hx,hax⟩),?_⟩
    intro x hx
    by_contra hn
    exact hx ((PrimeSpectrum.mem_vanishingIdeal _ _).mp ha x hn)
  refine ⟨0,?_,?_⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp h]
  simp

theorem shrink {X : Scheme.{0}} (V W : X.Opens) (hV : IsAffineOpen V)
    (S : Set X) (hf : S.Finite) (hv : S ⊆ V) (hw : S ⊆ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ S ⊆ U ∧ U ≤ W := by
  let i := hV.fromSpec
  obtain ⟨a,ha,hb⟩ := avoid (i ⁻¹' (W : Set X)) (W.isOpen.preimage i.continuous)
    (i ⁻¹' S) (hf.preimage i.isOpenEmbedding.injective.injOn)
    (Set.preimage_mono hw)
  refine ⟨_,hV.basicOpen a,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := show x ∈ Set.range i by
      rw [show Set.range i = V from hV.range_fromSpec]
      exact hv hx
    have h : y ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen a := by
      rw [hV.fromSpec_preimage_basicOpen]
      exact ha hx
    exact h
  rw [← hV.fromSpec_image_basicOpen]
  rintro x ⟨y,hy,rfl⟩
  exact hb hy

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.Independent
