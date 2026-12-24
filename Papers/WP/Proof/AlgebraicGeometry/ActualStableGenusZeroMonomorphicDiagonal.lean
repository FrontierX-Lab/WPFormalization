import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroGeometricRigidity

/-! The genus-zero part of the original stable stack has monomorphic diagonal and
trivial automorphisms, including all reducible curves and all nonreduced bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {n : ℕ} {S : Scheme.{0}} (F G : StableMarkedCurveFamily S 0 n)
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (hn : 3 ≤ n)

/-- The isomorphism locus of two stable rational families is represented by an
affine monomorphism locally of finite presentation over the original test scheme. -/
theorem exists_actualStableGenusZeroMonomorphicDiagonal (p : S ⟶ Spec (CommRingCat.of ℂ))
    (hn : 3 ≤ n) :
    ∃ Y : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y) ∧
      Mono Y.hom ∧ IsAffineHom Y.hom ∧ LocallyOfFinitePresentation Y.hom ∧
      FormallyUnramified Y.hom ∧ LocallyQuasiFinite Y.hom := by
  obtain ⟨Y, ⟨e⟩, ha, hp, hu, hq⟩ :=
    exists_actualStableMarkedRepresentative_finitePresentation F G p (by omega)
  exact ⟨Y, ⟨e⟩, actualStableGenusZero_representative_mono F G Y e, ha, hp, hu, hq⟩

include p hn in
/-- At most one marked isomorphism exists on any complex scheme. -/
theorem actualStableGenusZero_subsingleton : Subsingleton (F ⟶ G) := by
  obtain ⟨Y, ⟨e⟩, hm, _⟩ := exists_actualStableGenusZeroMonomorphicDiagonal F G p hn
  let a := Iso.homCongr (cartesianStableFamilyIdentity.app F) (cartesianStableFamilyIdentity.app G)
  let b : (Over.mk (𝟙 S) ⟶ Y) ≃ (F ⟶ G) := e.homEquiv.trans a
  refine ⟨fun u v => b.symm.injective ?_⟩
  apply (Over.forget S).map_injective
  exact (cancel_mono Y.hom).mp ((Over.w (b.symm u)).trans (Over.w (b.symm v)).symm)

include p hn in
/-- All automorphisms of the original marked family are trivial on the nose. -/
theorem actualStableGenusZero_automorphism_id (u : F ⟶ F) : u = 𝟙 F :=
  (actualStableGenusZero_subsingleton F F p hn).elim _ _

end WP.AlgebraicGeometry.MarkedCurves
