import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLocalizedFree
/-! Constructing the map of localized lattices without choices of bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Module TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A)
    [IsLocalization M S]

variable {D B : Type} [CommRing D] [CommRing B]
    [Algebra A D] [Algebra D B] [Algebra A B] [Algebra S B]
    [IsScalarTower A D B] [IsScalarTower A S B]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) B]
variable {E C : Type} [CommRing E] [CommRing C]
    [Algebra A E] [Algebra E C] [Algebra A C] [Algebra S C]
    [IsScalarTower A E C] [IsScalarTower A S C]
    [IsLocalization (Algebra.algebraMapSubmonoid E M) C]
    (i : D →ₐ[A] E)

include M in
theorem lattice_map (hi : Injective i) :
    ∃ j : B →ₐ[S] C, Injective j ∧ ∀ d, j (algebraMap D B d) = algebraMap E C (i d) := by
  let U := Algebra.algebraMapSubmonoid D M
  let _ : IsLocalization (U.map i.toRingHom) C := by
    change IsLocalization (U.map i) C
    unfold U
    rw [Algebra.algebraMapSubmonoid_map_eq]
    exact inferInstance
  let f : B →+* C := IsLocalization.map C i.toRingHom (Submonoid.le_comap_map U)
  have hf (d : D) : f (algebraMap D B d) = algebraMap E C (i d) :=
    IsLocalization.map_eq (Submonoid.le_comap_map U) d
  have he : f.comp (algebraMap S B) = algebraMap S C := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro r
    change f (algebraMap S B (algebraMap A S r)) = algebraMap S C (algebraMap A S r)
    rw [← IsScalarTower.algebraMap_apply A S B,← IsScalarTower.algebraMap_apply A S C,
      IsScalarTower.algebraMap_apply A D B,hf,i.commutes,
      ← IsScalarTower.algebraMap_apply A E C]
  exact ⟨{ f with commutes' := fun s => DFunLike.congr_fun he s },
    IsLocalization.map_injective_of_injective U B (g := i.toRingHom) C hi, hf⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
