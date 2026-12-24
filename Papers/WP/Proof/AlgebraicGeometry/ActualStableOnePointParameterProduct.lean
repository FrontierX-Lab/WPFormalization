import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointChartJointLifts

/-! Cartesian products of the fixed normalization axis with arbitrary affine complex charts. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable (R : Type) [CommRing R] [Algebra ℂ R]

private theorem parameterPushout :
    IsPushout (CommRingCat.ofHom (algebraMap ℂ R))
      (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) (CommRingCat.ofHom (algebraMap R R[X]))
      (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℂ R))) := by
  let i := CommRingCat.ofHom (algebraMap ℂ R)
  let j := CommRingCat.ofHom (algebraMap ℂ ℂ[X])
  let u := CommRingCat.ofHom (algebraMap R R[X])
  let v := CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℂ R))
  have h : i ≫ u = j ≫ v := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change C (algebraMap ℂ R c) = (C c).map (algebraMap ℂ R)
    rw [map_C]
  refine IsPushout.of_isColimit' ⟨h⟩
    (PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom
      (eval₂RingHom s.inl.hom (s.inr X))) ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    change eval₂ s.inl.hom (s.inr X) (C t) = s.inl t
    rw [eval₂_C]
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change eval₂ s.inl.hom (s.inr X) ((C c).map (algebraMap ℂ R)) = s.inr (C c)
      rw [map_C, eval₂_C]
      exact ConcreteCategory.congr_hom s.condition c
    · change eval₂ s.inl.hom (s.inr X) (X.map (algebraMap ℂ R)) = s.inr X
      rw [map_X, eval₂_X]
  · intro s m hm hn
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change m (C c) = eval₂ s.inl.hom (s.inr X) (C c)
      rw [eval₂_C]
      exact ConcreteCategory.congr_hom hm c
    · have he := ConcreteCategory.congr_hom hn X
      change m (X.map (algebraMap ℂ R)) = s.inr X at he
      change m X = eval₂ s.inl.hom (s.inr X) X
      rw [map_X] at he
      rw [eval₂_X, he]

/-- The literal polynomial ring over the ground chart gives the chart product. -/
theorem actualOnePointParameterProduct :
    IsPullback (Spec.algebraMap R R[X])
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℂ R))))
      (Spec.algebraMap ℂ R) actualOnePointNormalizedChartGround :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (parameterPushout R)

end WP.AlgebraicGeometry.MarkedCurves
