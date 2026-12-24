import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalPrincipalIdealAffineSpread
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! An original integral curve's normal affine chart contains a genuine
rational point with a principal defining ideal on a smaller original
affine neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1700000 in
-- Take a closed point on the original chart and spread its original principal maximal ideal.
/-- A nonempty normal affine chart of an original integral curve over
an algebraically closed field yields an actual rational Cartier point. -/
theorem actualNormalCurve_exists_principalRationalPoint
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] (hDim : topologicalKrullDim X ≤ 1)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsIntegrallyClosed Γ(X, U)] :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (a : Spec (CommRingCat.of K) ⟶ V.toScheme) (t : Γ(X, V)),
      a ≫ V.ι ≫ q = 𝟙 _ ∧ RingHom.ker (V.topIso.inv ≫ a.appTop).hom = Ideal.span {t} := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let A : CommRingCat := Γ(X, U)
  let _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let _ : IsDomain A := inferInstanceAs (IsDomain Γ(X, U))
  let _ : Algebra K A := (affineGroundConstants q U).hom.toAlgebra
  let _ : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A]
    change topologicalKrullDim (Spec A) ≤ 1
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
    exact (topologicalKrullDim_subspace_le X U).trans hDim
  let _ : Ring.DimensionLEOne A :=
    ⟨fun {_} h₁ h₂ ↦ h₂.isMaximal_of_ne_bot h₁⟩
  let _ : IsDedekindDomain A :=
    (isDedekindDomain_iff A (FractionRing A)).mpr
      ⟨inferInstance, inferInstance, inferInstance,
        fun {_} ↦ (isIntegrallyClosed_iff _).mp inferInstance⟩
  let qA := hU.fromSpec ≫ q
  let _ : LocallyOfFiniteType qA := inferInstanceAs (LocallyOfFiniteType (hU.fromSpec ≫ q))
  let _ : JacobsonSpace (Spec A) := LocallyOfFiniteType.jacobsonSpace qA
  let _ : Nonempty (Spec A) := ⟨hU.isoSpec.hom (Classical.choice ‹Nonempty U›)⟩
  have hOver : Spec.map (CommRingCat.ofHom (algebraMap K A)) = hU.fromSpec ≫ q := by
    change Spec.map (affineGroundConstants q U) = hU.fromSpec ≫ q
    rw [← specPreimage_affineGroundConstants hU, Spec.map_preimage]
  obtain ⟨x, _, hxClosed⟩ := nonempty_inter_closedPoints Set.univ_nonempty
    (isClosed_univ : IsClosed (Set.univ : Set (Spec A))).isLocallyClosed
  let a₀ := pointOfClosedPoint qA x hxClosed
  let aR := Spec.preimage a₀
  have haR : CommRingCat.ofHom (algebraMap K A) ≫ aR = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id, hOver]
    exact pointOfClosedPoint_comp qA x hxClosed
  let ε : A →ₐ[K] K := { aR.hom with commutes' := fun t ↦ ConcreteCategory.congr_hom haR t }
  let p := RingHom.ker ε.toRingHom
  let _ : p.IsPrime := RingHom.ker_isPrime ε.toRingHom
  let P := Localization.AtPrime p
  let _ : IsDedekindDomain P := IsLocalization.isDedekindDomain A p.primeCompl_le_nonZeroDivisors P
  have hp : (p.map (algebraMap A P)).IsPrincipal := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal p P]
    exact maximalIdeal_isPrincipal_of_isDedekindDomain P
  obtain ⟨d, u, hd, _, hu⟩ := actualPrimeIdeal_exists_principalAway A p hp
  let D := Localization.Away d
  let l := Spec.map (CommRingCat.ofHom (algebraMap A D))
  let _ : IsOpenImmersion l := IsOpenImmersion.of_isLocalization d
  let j := l ≫ hU.fromSpec
  let V := j.opensRange
  let e := j.isoOpensRange
  have hUnit : IsUnit (ε d) := isUnit_iff_ne_zero.mpr hd
  let ε' : D →+* K := IsLocalization.Away.lift d hUnit
  have hComp : ε'.comp (algebraMap A D) = ε.toRingHom := IsLocalization.Away.lift_comp _ _
  have hKer : RingHom.ker ε' = Ideal.span {algebraMap A D u} := by
    rw [← IsLocalization.map_under (Submonoid.powers d) D (RingHom.ker ε')]
    change (Ideal.comap (algebraMap A D) (RingHom.ker ε')).map (algebraMap A D) = _
    rw [RingHom.comap_ker, hComp]
    exact hu
  let a₁ := Spec.map (CommRingCat.ofHom ε')
  let a := a₁ ≫ e.hom
  let eΓ : Γ(X, V) ≅ CommRingCat.of D :=
    V.topIso.symm ≪≫ (Scheme.Γ.mapIso e.op) ≪≫ Scheme.ΓSpecIso (CommRingCat.of D)
  let t := eΓ.inv (algebraMap A D u)
  refine ⟨V, isAffineOpen_opensRange j, a, t, ?_, ?_⟩
  · change (a₁ ≫ e.hom) ≫ V.ι ≫ q = 𝟙 _
    rw [Category.assoc, ← Category.assoc e.hom, Scheme.Hom.isoOpensRange_hom_ι]
    change a₁ ≫ (l ≫ hU.fromSpec) ≫ q = 𝟙 _
    rw [Category.assoc l, ← hOver, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    ext k
    exact (RingHom.congr_fun hComp (algebraMap K A k)).trans (ε.commutes k)
  · have hMap : ((V.topIso.inv ≫ a.appTop) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom =
        ε'.comp eΓ.hom.hom := by
      change CommRingCat.Hom.hom ((V.topIso.inv ≫ (a₁ ≫ e.hom).appTop) ≫
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom) = _
      rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, Scheme.ΓSpecIso_naturality]
      rfl
    have hK : RingHom.ker (V.topIso.inv ≫ a.appTop).hom =
        RingHom.ker ((V.topIso.inv ≫ a.appTop) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom := by
      ext z
      simp only [RingHom.mem_ker, CommRingCat.hom_comp, RingHom.comp_apply]
      exact (map_eq_zero_iff _
        (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective).symm
    rw [hK, hMap, ← RingHom.comap_ker, hKer]
    have ht : Ideal.span {algebraMap A D u} = (Ideal.span {t}).map eΓ.hom.hom := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun z : D => Ideal.span ({z} : Set D))
        (eΓ.commRingCatIsoToRingEquiv.apply_symm_apply _).symm
    rw [ht]
    exact Ideal.comap_map_of_bijective _ eΓ.commRingCatIsoToRingEquiv.bijective

end WP.AlgebraicGeometry.MarkedCurves
