import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLocalSquare
/-! Rational points lift after localization of the base at their image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {k U S D H : Type} [Field k] [CommRing U] [CommRing S] [CommRing D] [CommRing H]
    [Algebra k S] [Algebra k D] [Algebra k H]
    [Algebra U S] [Algebra U D] [Algebra U H] [Algebra D H] [Algebra S H]
    [IsScalarTower U S H] [IsScalarTower U D H] [IsScalarTower k D H]
    (M : Submonoid U) [IsLocalization M S]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) H] (ρ : S →ₐ[k] k)

include M in
theorem lift_origin (v : D →ₐ[k] k) (hv : ∀ u, v (algebraMap U D u) = ρ (algebraMap U S u)) :
    ∃ z : Over ρ H, z.val.comp (IsScalarTower.toAlgHom k D H) = v := by
  have ht (a : Algebra.algebraMapSubmonoid D M) : IsUnit (v.toRingHom a) := by
    obtain ⟨a,ha⟩ := a
    obtain ⟨t,ht,rfl⟩ := ha
    change IsUnit (v (algebraMap U D t))
    rw [hv]
    exact (IsLocalization.map_units S (⟨t,ht⟩ : M)).map ρ
  let r : H →+* k := IsLocalization.lift ht
  have hr (d : D) : r (algebraMap D H d) = v d := IsLocalization.lift_eq ht d
  let a : H →ₐ[k] k := { r with
    commutes' := fun x => by
      change r (algebraMap k H x) = _
      rw [IsScalarTower.algebraMap_apply k D H,hr]
      exact v.commutes _ }
  have he : r.comp (algebraMap S H) = ρ.toRingHom := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro u
    change r (algebraMap S H (algebraMap U S u)) = ρ _
    rw [← IsScalarTower.algebraMap_apply U S H, IsScalarTower.algebraMap_apply U D H, hr, hv]
  exact ⟨⟨a,fun s => DFunLike.congr_fun he s⟩,DFunLike.ext _ _ hr⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
