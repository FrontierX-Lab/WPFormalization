import Papers.WP.Proof.AlgebraicGeometry.ActualPinchSplitBranchCompletion
import Papers.WP.Proof.AlgebraicGeometry.ActualPinchSplitBranchCoordinates

/-! The actual split coordinates of the nodal origin identify its completion with the
pinching of two actual branch refinements. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion Polynomial WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite

namespace WP.AlgebraicGeometry

variable {K T₀ T₁ : Type} [Field K] [CommRing T₀] [CommRing T₁]
    [Algebra K T₀] [Algebra K T₁] (r₀ : T₀ →ₐ[K] K) (r₁ : T₁ →ₐ[K] K)

private abbrev f₀ := actualSplitPinchLeft (D := T₁) r₀
private abbrev f₁ := actualSplitPinchRight (B := T₀) r₁
private abbrev R := (f₀ r₀).equalizer (f₁ r₁)
private abbrev origin : R r₀ r₁ →ₐ[K] K := (f₀ r₀).comp (R r₀ r₁).val
private abbrev p₀ := (atOrigin K).comp (AlgHom.fst K K[X] K[X])
private abbrev p₁ := (atOrigin K).comp (AlgHom.snd K K[X] K[X])

private theorem branch_completion_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] (f : A →ₐ[K] B) (g : B →ₐ[K] C)
    (ρ : C →ₐ[K] K) :
    (actualPinchBranchCompletionMap g ρ).comp (actualPinchBranchCompletionMap f (ρ.comp g)) =
      actualPinchBranchCompletionMap (g.comp f) ρ := by
  unfold actualPinchBranchCompletionMap
  exact actualAdicCompletionMap_comp _ _ _ _ _ _ _ _

private theorem branch_completion_equiv_bijective {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (ρ : B →ₐ[K] K) :
    Function.Bijective (actualPinchBranchCompletionMap e.toAlgHom ρ) := by
  let φ : A →+* B := e.toAlgHom.toRingHom
  have hφ : Function.Bijective φ := e.bijective
  let I : Ideal A := RingHom.ker (ρ.comp e.toAlgHom).toRingHom
  let J : Ideal B := RingHom.ker ρ.toRingHom
  have hI : I = J.comap φ := rfl
  have hMap : I.map φ = J := by
    rw [hI]
    exact Ideal.map_comap_of_surjective φ hφ.2 J
  unfold actualPinchBranchCompletionMap
  apply actualAdicCompletionMap_bijective_of_quotients φ I J _ hφ.2
  intro n
  rw [← hMap, ← Ideal.map_pow, Ideal.comap_map_of_bijective φ hφ]

private theorem branch_completion_fst_bijective :
    Function.Bijective (actualPinchBranchCompletionMap (AlgHom.fst K K[X] K[X]) (atOrigin K)) :=
  actualAdicCompletionProduct_fst_bijective (RingHom.ker (atOrigin K).toRingHom)

private theorem branch_completion_snd_bijective :
    Function.Bijective (actualPinchBranchCompletionMap (AlgHom.snd K K[X] K[X]) (atOrigin K)) :=
  actualAdicCompletionProduct_snd_bijective (RingHom.ker (atOrigin K).toRingHom)

private theorem node_residues_ne : p₀ (K := K) ≠ p₁ (K := K) :=
  actualPinchSplitBranchResidues_ne (atOrigin K) (atOrigin K)

private theorem origin_coordinate :
    (actualPinchOriginResidue (p₀ (K := K)) (p₁ (K := K))).comp
      (actualSplitNodePinchCoordinates K).toAlgHom = nodeResidue K := by
  apply DFunLike.ext
  intro x
  rfl

variable (v₀ : Polynomial K →ₐ[K] T₀) (v₁ : Polynomial K →ₐ[K] T₁)

private abbrev a₀ := v₀.comp (AlgHom.fst K K[X] K[X])
private abbrev a₁ := v₁.comp (AlgHom.snd K K[X] K[X])
private abbrev A := (a₀ v₀).prod (a₁ v₁)

set_option maxHeartbeats 3200000 in
-- The polynomial parameters pass through the actual product branch etale refinements.
/-- The original split nodal coordinate map to the pinching of the actual refinements has
the original origin residue and is an isomorphism on completions. -/
theorem actualPinchSplitNodeCompletion_exists
    (h₀ : r₀.comp v₀ = atOrigin K) (h₁ : r₁.comp v₁ = atOrigin K)
    (ha₀ : Function.Bijective (actualPinchBranchCompletionMap v₀ r₀))
    (ha₁ : Function.Bijective (actualPinchBranchCompletionMap v₁ r₁)) :
    ∃ b : CoordinateRing K →ₐ[K] R r₀ r₁,
      (origin r₀ r₁).comp b = nodeResidue K ∧
      Function.Bijective (actualPinchBranchCompletionMap b (origin r₀ r₁)) := by
  have hr₀ : r₀.comp (a₀ v₀) = p₀ := by
    apply DFunLike.ext
    intro z
    exact DFunLike.congr_fun h₀ z.1
  have hr₁ : r₁.comp (a₁ v₁) = p₁ := by
    apply DFunLike.ext
    intro z
    exact DFunLike.congr_fun h₁ z.2
  have hf₀ : Function.Bijective (actualPinchBranchCompletionMap (a₀ v₀) r₀) := by
    let P (r : Polynomial K →ₐ[K] K) : Prop :=
      Function.Bijective (actualPinchBranchCompletionMap (AlgHom.fst K K[X] K[X]) r)
    have hp : P (atOrigin K) := branch_completion_fst_bijective
    have hproj : P (r₀.comp v₀) := h₀.symm ▸ hp
    rw [a₀, ← branch_completion_comp]
    exact ha₀.comp hproj
  have hf₁ : Function.Bijective (actualPinchBranchCompletionMap (a₁ v₁) r₁) := by
    let P (r : Polynomial K →ₐ[K] K) : Prop :=
      Function.Bijective (actualPinchBranchCompletionMap (AlgHom.snd K K[X] K[X]) r)
    have hp : P (atOrigin K) := branch_completion_snd_bijective
    have hproj : P (r₁.comp v₁) := h₁.symm ▸ hp
    rw [a₁, ← branch_completion_comp]
    exact ha₁.comp hproj
  let layer := A v₀ v₁
  let f : T₀ × T₁ →ₐ[K] K := f₀ r₀
  let g : T₀ × T₁ →ₐ[K] K := f₁ r₁
  have hf : f.comp layer = p₀ := hr₀
  have hg : g.comp layer = p₁ := hr₁
  let C := (f.comp layer).equalizer (g.comp layer)
  let c : C →ₐ[K] R r₀ r₁ := actualTwoRationalPointsPinchMap layer f g
  have hc : Function.Bijective
      (actualPinchBranchCompletionMap (B := C) (D := R r₀ r₁) c (origin r₀ r₁)) := by
    have hComp := actualTwoRationalPointsPinchCompletionMap_splitBranches_bijective
      (a₀ v₀) (a₁ v₁) r₀ r₁ (by rw [hr₀, hr₁]; exact node_residues_ne) hf₀ hf₁
    exact actualTwoRationalPointsPinchOrigin_completionMap_bijective layer f g hComp
  let e := actualSplitNodePinchCoordinates K
  have heq : (p₀ (K := K)).equalizer (p₁ (K := K)) = (f.comp layer).equalizer (g.comp layer) := by
    rw [hf, hg]
  let E : CoordinateRing K ≃ₐ[K] C := e.trans (Subalgebra.equivOfEq _ _ heq)
  refine ⟨c.comp E.toAlgHom, ?_, ?_⟩
  · apply DFunLike.ext
    intro x
    change (f.comp layer) (E x).val = nodeResidue K x
    have hEx : (E x).val = (e x).val := rfl
    rw [hEx, hf]
    exact DFunLike.congr_fun origin_coordinate x
  · rw [← branch_completion_comp]
    exact hc.comp (branch_completion_equiv_bijective E _)

end WP.AlgebraicGeometry
