import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceOpenImage
/-! Passing genuine neighbourhoods through a common open of two affine curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function AlgebraicGeometry CategoryTheory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

abbrev rational {T : Type} [CommRing T] [Algebra K T] (u : T →ₐ[K] K) :=
  Spec.map (CommRingCat.ofHom u.toRingHom) (IsLocalRing.closedPoint K)

theorem common_neighbourhood (i : B →ₐ[K] C) (v : B →ₐ[K] K) (w : C →ₐ[K] K)
    (hi : Injective i) (hf : i.toRingHom.Finite) (hw : ∀ b, w (i b) = v b)
    (h : ∀ c : C, ∃ a b : B, v a ≠ 0 ∧ i a * c = i b) :
    ∃ (U : Scheme.{0}) (p : U ⟶ Spec (CommRingCat.of B))
      (q : U ⟶ Spec (CommRingCat.of C)) (x : U),
      IsOpenImmersion p ∧ IsOpenImmersion q ∧ p x = rational v ∧ q x = rational w ∧
      p ≫ Spec.algebraMap K B = q ≫ Spec.algebraMap K C := by
  obtain ⟨s,hs,hc⟩ := common_open i v hf h
  let T := Localization.Away (i s)
  let j := algebraMap C T
  let _ : Algebra B T := (j.comp i.toRingHom).toAlgebra
  let _ : IsLocalization.Away s T := open_image i hi s hc (fun _ => rfl)
  have hu : IsUnit (w.toRingHom (i s)) := isUnit_iff_ne_zero.mpr (by change w (i s) ≠ 0; rwa [hw])
  let z : T →+* K := IsLocalization.Away.lift (i s) hu
  let u := Spec.map (CommRingCat.ofHom z)
  have hq : u ≫ Spec.algebraMap C T = Spec.map (CommRingCat.ofHom w.toRingHom) := by
    unfold u Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext (IsLocalization.Away.lift_eq (S := T) (i s) hu)))
  have hp : u ≫ Spec.algebraMap B T = Spec.map (CommRingCat.ofHom v.toRingHom) := by
    unfold u Spec.algebraMap
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact (IsLocalization.Away.lift_eq (S := T) (i s) hu (i b)).trans (hw b)
  refine ⟨Spec (CommRingCat.of T),Spec.algebraMap B T,Spec.algebraMap C T,
    u (IsLocalRing.closedPoint K),IsOpenImmersion.of_isLocalization s,
    IsOpenImmersion.of_isLocalization (i s),?_,?_,?_⟩
  · rw [← Scheme.Hom.comp_apply,hp]
  · rw [← Scheme.Hom.comp_apply,hq]
  · unfold Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun k => congrArg j (i.commutes k)))

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
