import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMarkedTensorPullback
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Actual affine source charts after an affine change of the coefficient scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry

variable {A S T : Type} [CommRing A] [CommRing S] [CommRing T] [Algebra A S] [Algebra A T]
variable {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of A))
  (a : Spec (CommRingCat.of S) ⟶ X)
private abbrev t := Spec.map (CommRingCat.ofHom (algebraMap A T))
private abbrev s := Spec.map (CommRingCat.ofHom (algebraMap A S))
private abbrev l := Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[A] S)))
private abbrev r := Spec.map (CommRingCat.ofHom
  (Algebra.TensorProduct.includeRight (R := A) (A := T) (B := S)).toRingHom)

variable (ha : a ≫ c = s (A := A))

/-- The literal tensor spectrum maps to the actual pulled back scheme
through its original affine source chart. -/
def actualAffineTensorOpenPullback :
    Spec (CommRingCat.of (T ⊗[A] S)) ⟶ pullback c (t (A := A) (T := T)) :=
  let h := MarkedCurves.actualAffineMarkedTensorPullbackIso (R := A) (A := S) (B := T)
  h.inv ≫ pullback.map (s (A := A) (S := S)) (t (A := A) (T := T))
    c (t (A := A) (T := T)) a (𝟙 _) (𝟙 _) (by simpa using ha.symm) (by simp)

/-- The actual tensor chart retains its original source map. -/
theorem actualAffineTensorOpenPullback_fst :
    actualAffineTensorOpenPullback (T := T) c a ha ≫ pullback.fst _ _ = r (A := A) (T := T) ≫ a := by
  let h := MarkedCurves.actualAffineMarkedTensorPullbackIso (R := A) (A := S) (B := T)
  have hr : h.inv ≫ pullback.fst s t = r := by
    rw [← MarkedCurves.actualAffineMarkedTensorPullbackIso_fst, Iso.inv_hom_id_assoc]
  simp only [actualAffineTensorOpenPullback, Category.assoc, pullback.lift_fst]
  rw [← Category.assoc, hr]

/-- The actual tensor chart retains its original changed-base map. -/
theorem actualAffineTensorOpenPullback_snd :
    actualAffineTensorOpenPullback (T := T) c a ha ≫ pullback.snd _ _ = l (A := A) (S := S) := by
  let h := MarkedCurves.actualAffineMarkedTensorPullbackIso (R := A) (A := S) (B := T)
  have hl : h.inv ≫ pullback.snd s t = l := by
    rw [← MarkedCurves.actualAffineMarkedTensorPullbackIso_snd, Iso.inv_hom_id_assoc]
  simp only [actualAffineTensorOpenPullback, Category.assoc, pullback.lift_snd, Category.comp_id]
  exact hl

/-- The literal tensor chart is the Cartesian restriction of the original
affine chart to the actual pulled-back scheme. -/
theorem actualAffineTensorOpenPullback_isPullback :
    IsPullback (r (A := A) (T := T) (S := S)) (actualAffineTensorOpenPullback (T := T) c a ha)
      a (pullback.fst c t) := by
  let h := MarkedCurves.actualAffineMarkedTensorPullbackIso (R := A) (A := S) (B := T)
  let hOuter : IsPullback (r (A := A) (T := T) (S := S)) l s t :=
    (IsPullback.of_hasPullback s t).of_iso h (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, h, MarkedCurves.actualAffineMarkedTensorPullbackIso_fst])
      (by simp only [Iso.refl_hom, Category.comp_id, h, MarkedCurves.actualAffineMarkedTensorPullbackIso_snd])
      (by simp) (by simp)
  have hCart : IsPullback r
      (actualAffineTensorOpenPullback (T := T) c a ha ≫ pullback.snd c t) (a ≫ c) t := by
    rw [actualAffineTensorOpenPullback_snd, ha]
    exact hOuter
  exact hCart.of_bot (actualAffineTensorOpenPullback_fst c a ha).symm (IsPullback.of_hasPullback c t)

/-- Original affine open charts stay open on the actual tensor change. -/
instance actualAffineTensorOpenPullback_isOpenImmersion [IsOpenImmersion a] :
    IsOpenImmersion (actualAffineTensorOpenPullback (T := T) c a ha) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (actualAffineTensorOpenPullback_isPullback c a ha) inferInstance

/-- An actual affine tensor chart has the full inverse image of the
original affine open as its range. -/
theorem actualAffineTensorOpenPullback_opensRange [IsOpenImmersion a] :
    (actualAffineTensorOpenPullback (T := T) c a ha).opensRange =
      pullback.fst c (t (A := A) (T := T)) ⁻¹ᵁ a.opensRange := by
  let h := actualAffineTensorOpenPullback_isPullback (T := T) c a ha
  apply TopologicalSpace.Opens.ext
  change Set.range (actualAffineTensorOpenPullback (T := T) c a ha) = _
  rw [← h.isoPullback_hom_snd]
  have hOpen : (h.isoPullback.hom ≫ pullback.snd a (pullback.fst c t)).opensRange =
      pullback.fst c (t (A := A) (T := T)) ⁻¹ᵁ a.opensRange := by
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackSnd]
  exact congrArg (fun W : (pullback c (t (A := A) (T := T))).Opens =>
    (W : Set ↥(pullback c (t (A := A) (T := T))))) hOpen

/-- The actual transition of affine tensor charts is the literal base change
of the original affine coordinate ring homomorphism. -/
theorem actualAffineTensorOpenPullback_naturality
    {U : Type} [CommRing U] [Algebra A U] (w : S →ₐ[A] U)
    (b : Spec (CommRingCat.of U) ⟶ X) (hb : b ≫ c = s (A := A) (S := U))
    (hw : Spec.map (CommRingCat.ofHom w.toRingHom) ≫ a = b) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (.id A T) w).toRingHom) ≫
      actualAffineTensorOpenPullback (T := T) c a ha =
        actualAffineTensorOpenPullback (T := T) c b hb := by
  let d := Algebra.TensorProduct.map (.id A T) w
  let j := Spec.map (CommRingCat.ofHom d.toRingHom)
  have hRight : j ≫ r (A := A) (T := T) (S := S) =
      r (A := A) (T := T) (S := U) ≫ Spec.map (CommRingCat.ofHom w.toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change d ((1 : T) ⊗ₜ[A] x) = (1 : T) ⊗ₜ[A] w x
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hLeft : j ≫ l (A := A) (S := S) = l (A := A) (S := U) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change d (x ⊗ₜ[A] (1 : S)) = x ⊗ₜ[A] (1 : U)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  change j ≫ actualAffineTensorOpenPullback (T := T) c a ha = _
  apply pullback.hom_ext
  · rw [Category.assoc, actualAffineTensorOpenPullback_fst, ← Category.assoc j, hRight, Category.assoc,
      hw, actualAffineTensorOpenPullback_fst]
  · rw [Category.assoc, actualAffineTensorOpenPullback_snd, hLeft, actualAffineTensorOpenPullback_snd]

end WP.AlgebraicGeometry
