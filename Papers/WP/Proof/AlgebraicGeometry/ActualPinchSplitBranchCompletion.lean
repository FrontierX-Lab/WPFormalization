import Papers.WP.Proof.AlgebraicGeometry.ActualAdicCompletionProductBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualAdicCompletionMapComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualPinchCompletionBranchChange
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchOrigin

/-! A common refinement of the actual normalized branches identifies the actual
completed local pinching whenever it identifies the two original branch completions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion

namespace WP.AlgebraicGeometry

variable {K B T₀ T₁ : Type} [Field K] [CommRing B]
    [CommRing T₀] [CommRing T₁]
    [Algebra K B] [Algebra K T₀] [Algebra K T₁]
    (a₀ : B →ₐ[K] T₀) (a₁ : B →ₐ[K] T₁) (r₀ : T₀ →ₐ[K] K) (r₁ : T₁ →ₐ[K] K)

private abbrev f₀ := r₀.comp (AlgHom.fst K T₀ T₁)
private abbrev f₁ := r₁.comp (AlgHom.snd K T₀ T₁)
private abbrev F := a₀.prod a₁
private abbrev J {A : Type} [CommRing A] [Algebra K A] (r : A →ₐ[K] K) :=
  RingHom.ker r.toRingHom

/-- The two original evaluations on the split branch refinement are distinct. -/
theorem actualPinchSplitBranchResidues_ne : f₀ (T₁ := T₁) r₀ ≠ f₁ (T₀ := T₀) r₁ := by
  intro h
  have h' := congrArg (fun q : T₀ × T₁ →ₐ[K] K => q (1, 0)) h
  change r₀ (1 : T₀) = r₁ (0 : T₁) at h'
  rw [map_one, _root_.map_zero] at h'
  exact one_ne_zero h'

private theorem factor_fst :
    (adicCompletionMap_of_map_le (RingHom.fst T₀ T₁) ((J r₀).comap (RingHom.fst T₀ T₁))
      (J r₀) Ideal.map_comap_le).comp
        (actualPinchBranchCompletionMap (F a₀ a₁) (f₀ (T₁ := T₁) r₀)) =
      actualPinchBranchCompletionMap a₀ r₀ := by
  change (adicCompletionMap_of_map_le (RingHom.fst T₀ T₁)
      ((J r₀).comap (RingHom.fst T₀ T₁))
      (J r₀) Ideal.map_comap_le).comp
        (adicCompletionMap_of_map_le (F a₀ a₁).toRingHom (J (r₀.comp a₀))
          ((J r₀).comap (RingHom.fst T₀ T₁)) _) = actualPinchBranchCompletionMap a₀ r₀
  rw [actualAdicCompletionMap_comp]
  rfl

private theorem factor_snd :
    (adicCompletionMap_of_map_le (RingHom.snd T₀ T₁) ((J r₁).comap (RingHom.snd T₀ T₁))
      (J r₁) Ideal.map_comap_le).comp
        (actualPinchBranchCompletionMap (F a₀ a₁) (f₁ (T₀ := T₀) r₁)) =
      actualPinchBranchCompletionMap a₁ r₁ := by
  change (adicCompletionMap_of_map_le (RingHom.snd T₀ T₁)
      ((J r₁).comap (RingHom.snd T₀ T₁))
      (J r₁) Ideal.map_comap_le).comp
        (adicCompletionMap_of_map_le (F a₀ a₁).toRingHom (J (r₁.comp a₁))
          ((J r₁).comap (RingHom.snd T₀ T₁)) _) = actualPinchBranchCompletionMap a₁ r₁
  rw [actualAdicCompletionMap_comp]
  rfl

set_option maxHeartbeats 2300000 in
-- Recover each original branch from its actual product branch before gluing the two completions.
/-- The actual comparison on the original pinching is an isomorphism on completions if
its actual common branch refinement is so on each retained branch. -/
theorem actualTwoRationalPointsPinchCompletionMap_splitBranches_bijective
    (h : r₀.comp a₀ ≠ r₁.comp a₁)
    (ha : Function.Bijective (actualPinchBranchCompletionMap a₀ r₀))
    (hb : Function.Bijective (actualPinchBranchCompletionMap a₁ r₁)) :
    Function.Bijective
      (actualTwoRationalPointsPinchCompletionMap (F a₀ a₁) (f₀ r₀) (f₁ r₁)) := by
  apply actualTwoRationalPointsPinchCompletionMap_bijective _ _ _ h
    (actualPinchSplitBranchResidues_ne r₀ r₁)
  · have hProj := actualAdicCompletionProduct_fst_bijective (S := T₁) (J r₀)
    apply (Function.Bijective.of_comp_iff' hProj _).mp
    change Function.Bijective ((adicCompletionMap_of_map_le (RingHom.fst T₀ T₁)
      ((J r₀).comap (RingHom.fst T₀ T₁)) (J r₀) Ideal.map_comap_le).comp
        (actualPinchBranchCompletionMap (F a₀ a₁) (f₀ r₀)))
    rw [factor_fst]
    exact ha
  · have hProj := actualAdicCompletionProduct_snd_bijective (R := T₀) (J r₁)
    apply (Function.Bijective.of_comp_iff' hProj _).mp
    change Function.Bijective ((adicCompletionMap_of_map_le (RingHom.snd T₀ T₁)
      ((J r₁).comap (RingHom.snd T₀ T₁)) (J r₁) Ideal.map_comap_le).comp
        (actualPinchBranchCompletionMap (F a₀ a₁) (f₁ r₁)))
    rw [factor_snd]
    exact hb

private theorem transfer_ideal {A D : Type} [CommRing A] [CommRing D] [Algebra K A] [Algebra K D]
    (f : A →ₐ[K] D) (r : D →ₐ[K] K) (I : Ideal A) (J : Ideal D)
    (hI : I = RingHom.ker (r.comp f).toRingHom) (hJ : J = RingHom.ker r.toRingHom)
    (hle : I.map f.toRingHom ≤ J)
    (h : Function.Bijective (adicCompletionMap_of_map_le f.toRingHom I J hle)) :
    Function.Bijective (actualPinchBranchCompletionMap f r) := by
  subst I J
  exact h

section OriginCompletion

variable {U V : Type} [CommRing U] [CommRing V] [Algebra K U] [Algebra K V]
    (a : U →ₐ[K] V) (f g : V →ₐ[K] K)

private abbrev sourcePinch := (f.comp a).equalizer (g.comp a)
private abbrev targetPinch := f.equalizer g

private abbrev pinchMap : sourcePinch a f g →ₐ[K] targetPinch f g :=
  actualTwoRationalPointsPinchMap a f g

private abbrev pinchResidue : targetPinch f g →ₐ[K] K := actualPinchOriginResidue f g

private theorem pinchResidue_comp :
    (pinchResidue f g).comp (pinchMap a f g) =
      actualPinchOriginResidue (f.comp a) (g.comp a) := by
  apply DFunLike.ext
  intro x
  rfl

private theorem origin_map_le :
    (actualPinchOriginIdeal (f.comp a) (g.comp a)).map (pinchMap a f g).toRingHom ≤
      actualPinchOriginIdeal f g := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  exact hx

/-- A bijection on the original conductor completions is a bijection on the completions
defined by the two actual rational residue maps. -/
theorem actualTwoRationalPointsPinchOrigin_completionMap_bijective
    (h : Function.Bijective (actualTwoRationalPointsPinchCompletionMap a f g)) :
    Function.Bijective (actualPinchBranchCompletionMap
      (B := sourcePinch a f g) (D := targetPinch f g) (pinchMap a f g) (pinchResidue f g)) := by
  let I : Ideal (sourcePinch a f g) := actualPinchOriginIdeal (f.comp a) (g.comp a)
  let J : Ideal (targetPinch f g) := actualPinchOriginIdeal f g
  have hI : I = RingHom.ker ((pinchResidue f g).comp (pinchMap a f g)).toRingHom := by
    rw [pinchResidue_comp]
    exact actualPinchOriginIdeal_eq_ker (f.comp a) (g.comp a)
  have hJ : J = RingHom.ker (pinchResidue f g).toRingHom := actualPinchOriginIdeal_eq_ker f g
  have hle : I.map (pinchMap a f g).toRingHom ≤ J := origin_map_le a f g
  have h' : Function.Bijective (adicCompletionMap_of_map_le (pinchMap a f g).toRingHom I J hle) := h
  exact transfer_ideal (pinchMap a f g) (pinchResidue f g) I J hI hJ hle h'

end OriginCompletion

end WP.AlgebraicGeometry
