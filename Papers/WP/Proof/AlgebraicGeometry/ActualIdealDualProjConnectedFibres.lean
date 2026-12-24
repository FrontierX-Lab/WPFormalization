import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealDualRelativeProj
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjScalarChange
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! The actual affine field fibres of the ideal-dual Proj are connected projective spectra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open TopologicalSpace

namespace WP.AlgebraicGeometry

/-- A nonempty projective spectrum with integral-domain homogeneous ring is
irreducible, with the actual zero homogeneous prime as generic point. -/
theorem actualProj_irreducible_of_domain_of_nonempty
    {A : Type} [CommRing A] [IsDomain A] {ι : Type} [SetLike ι A] [AddSubmonoidClass ι A]
    (G : ℕ → ι) [GradedRing G] [Nonempty (ProjectiveSpectrum G)] :
    IrreducibleSpace (ProjectiveSpectrum G) := by
  let p := Classical.choice (inferInstance : Nonempty (ProjectiveSpectrum G))
  let z : ProjectiveSpectrum G := ⟨⊥, Ideal.isPrime_bot, fun h => p.not_irrelevant_le (h.trans bot_le)⟩
  apply (irreducibleSpace_def _).mpr
  have hAll : closure ({z} : Set (ProjectiveSpectrum G)) = Set.univ := by
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, ProjectiveSpectrum.vanishingIdeal_singleton]
    exact ProjectiveSpectrum.zeroLocus_bot G
  change IsIrreducible (Set.univ : Set (ProjectiveSpectrum G))
  rw [← hAll]
  exact (isIrreducible_singleton (x := z)).closure

/-- A nonempty field fibre of the intrinsic symmetric Proj is connected. -/
theorem intrinsicSymmetricProj_connected_of_nonempty
    (K M : Type) [Field K] [AddCommGroup M] [Module K M]
    [Nonempty (intrinsicSymmetricProj K M)] : ConnectedSpace (intrinsicSymmetricProj K M) := by
  let b := Module.Free.chooseBasis K M
  let e := (symmetricPresentationEquiv K M).symm.trans (SymmetricAlgebra.equivMvPolynomial b)
  let : IsDomain (SymmetricPresentation K M) := Function.Injective.isDomain e.toRingHom e.injective
  let G := symmetricPresentationGrading K M
  let : GradedAlgebra G := symmetricPresentation_gradedAlgebra K M
  let : Nonempty (ProjectiveSpectrum G) := inferInstanceAs (Nonempty (intrinsicSymmetricProj K M))
  let : IrreducibleSpace (ProjectiveSpectrum G) := actualProj_irreducible_of_domain_of_nonempty G
  exact inferInstanceAs (ConnectedSpace (ProjectiveSpectrum G))

namespace MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))] (I : X.IdealSheafData)

/-- The actual global ideal-dual Proj has geometrically connected fibres if its
actual contraction is surjective. The fibres are the original field Proj of
its extended symmetric algebra, including at the actual nodal points. -/
theorem actualIdealDualRelativeProj_geometricallyConnected_of_surjective
    [Surjective (actualIdealDualRelativeProj_toBase I)] :
    GeometricallyConnected (actualIdealDualRelativeProj_toBase I) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ v
  let x := IsLocalRing.closedPoint K
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := v x) trivial
  let U : X.affineOpens := ⟨V, hV⟩
  let a := hV.fromSpec
  let c := actualIdealDualRelativeProj_toBase I
  have hR : Set.range v ⊆ Set.range a := by
    rw [hV.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    have ht : t = x := Subsingleton.elim _ _
    rwa [ht]
  let v₀ := IsOpenImmersion.lift a v hR
  have hv₀ : v₀ ≫ a = v := IsOpenImmersion.lift_fac _ _ _
  let A := Γ(X, V)
  let ψ := (Spec.preimage v₀).hom
  let : Algebra A K := ψ.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap A K)) = v₀ := Spec.map_preimage v₀
  let M := Module.Dual A (I.ideal U)
  have h0 := intrinsicSymmetricProjScalarChange_isPullback A K M
  have h1 := actualIdealDualRelativeProj_chart_isPullback I U
  have h2 := h0.paste_horiz h1
  change IsPullback _ _ c (Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ a) at h2
  rw [hψ, hv₀] at h2
  let e := h2.isoPullback
  let : Nonempty ↥(pullback c v) := Function.Surjective.nonempty (pullback.snd c v).surjective
  let : Nonempty (intrinsicSymmetricProj K (K ⊗[A] M)) :=
    ⟨e.inv (Classical.choice (inferInstance : Nonempty ↥(pullback c v)))⟩
  let : ConnectedSpace (intrinsicSymmetricProj K (K ⊗[A] M)) := intrinsicSymmetricProj_connected_of_nonempty _ _
  exact e.hom.homeomorph.connectedSpace_iff.mp inferInstance

end MarkedCurves

end WP.AlgebraicGeometry
