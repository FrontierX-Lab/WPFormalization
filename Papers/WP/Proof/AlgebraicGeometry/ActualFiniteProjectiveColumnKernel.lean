import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectivePowerCoordinates

/-! Transporting a tested projective column kernel along a linear realization. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry

/-- Read an idempotent kernel through an injective linear map with prescribed range. -/
theorem actualFiniteProjectivePowerCoordinates_image_kernel
    {S W A : Type} [CommRing S] [AddCommGroup W] [Module S W]
    [AddCommGroup A] [Module S A] {r : ℕ} (f : W →ₗ[S] A)
    (hf : Function.Injective f) (P : Submodule S A) (hP : f.range = P)
    (w : Fin r → W) (hw : Submodule.span S (Set.range w) = ⊤)
    (v : Fin r → A) (hv : ∀ i, v i = f (w i)) (E : Matrix (Fin r) (Fin r) S)
    (hker : ∀ c : Fin r → S, (∑ i, c i • w i) = 0 ↔ E.mulVec c = 0) :
    Submodule.span S (Set.range v) = P ∧
      ∀ c : Fin r → S, (∑ i, c i • v i) = 0 ↔ E.mulVec c = 0 := by
  obtain ⟨_, hspan, hk⟩ := actualFiniteProjectivePowerCoordinates_image f hf P hP w hw v hv
  exact ⟨hspan, fun c => (hk c).trans (hker c)⟩

end WP.AlgebraicGeometry
