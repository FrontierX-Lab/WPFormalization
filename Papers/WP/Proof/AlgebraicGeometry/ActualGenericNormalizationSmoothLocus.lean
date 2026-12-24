import Papers.WP.Proof.AlgebraicGeometry.ActualNormalAffineAbsoluteNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularConductorLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothCurveStalk

/-! The original global normalization is an isomorphism locally at
each point of the actual relative smooth locus of a nodal field curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 1600000 in
-- Choose the standard smooth presentation in the actual original smooth neighbourhood.
/-- At a genuine smooth point of the original field curve there is an
actual affine open on which the original normalized projection is an
isomorphism. -/
theorem actualGenericStalkNormalization_smoothAffine_isIso {x : X} (hx : SmoothAt q x) :
    ∃ (A : Type) (_r : CommRing A) (i : Spec (CommRingCat.of A) ⟶ X) (_ : IsOpenImmersion i),
      ∃ y : Spec (CommRingCat.of A), i y = x ∧
        IsIso (pullback.snd (actualGenericStalkCoproductMap X).fromNormalization i) := by
  obtain ⟨U, k, hk, u, hu, hs⟩ := hx
  let _ : IsOpenImmersion k := hk
  let p := k ≫ q
  let _ : SmoothOfRelativeDimension 1 p := hs
  obtain ⟨V, _, O, hO, hxO, hle, hSmooth⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := p) u
  have hTop : V = ⊤ := by
    apply top_unique
    intro z _
    rw [Subsingleton.elim z (p u)]
    exact hle hxO
  subst V
  let A := Γ(U, O)
  let R := CommRingCat.of K
  let t := (p.appLE (⊤ : (Spec R).Opens) O hle).hom
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm
  have hStd : (t.comp e.toRingHom).IsStandardSmoothOfRelativeDimension 1 :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).right t e hSmooth
  obtain ⟨a, _, ha⟩ := hStd.exists_etale_mvPolynomial
  let b := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm.toRingEquiv
  let al : Algebra (Polynomial K) A := (a.comp b.toRingHom).toAlgebra
  let _ : Algebra.Etale (Polynomial K) A := RingHom.Etale.respectsIso.right a b ha
  let i := hO.fromSpec ≫ k
  let _ : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (hO.fromSpec ≫ k))
  let _ : IsReduced (Spec A) := isReduced_of_isOpenImmersion i
  let _ : _root_.IsReduced A := (affine_isReduced_iff A).mp inferInstance
  let _ : IsLocallyNoetherian (Spec A) := LocallyOfFiniteType.isLocallyNoetherian i
  let _ : IsNoetherianRing A := isLocallyNoetherian_Spec.mp inferInstance
  have hMem : u ∈ Set.range hO.fromSpec := by rwa [IsAffineOpen.range_fromSpec]
  obtain ⟨y, hy⟩ := hMem
  have hyx : i y = x := (congrArg k hy).trans hu
  let E := actualGenericStalkNormalization_affinePullbackIso A i
  let _ : IsIso (actualAffineTotalQuotientMap A).fromNormalization :=
    actualEtaleNormalAffine_absoluteNormalization_isIso (Polynomial K) A
  have hE := actualGenericStalkNormalization_affinePullbackIso_over A i
  refine ⟨A, inferInstance, i, inferInstance, y, hyx, ?_⟩
  let _ : IsIso (E.hom ≫ pullback.snd (actualGenericStalkCoproductMap X).fromNormalization i) :=
    hE ▸ inferInstanceAs (IsIso (actualAffineTotalQuotientMap A).fromNormalization)
  exact IsIso.of_isIso_comp_left E.hom _

/-- The genuine original normalized projection is injective off the
actual reduced original singular scheme. -/
theorem actualGenericStalkNormalization_injOn_off_singular :
    let f := (actualGenericStalkCoproductMap X).fromNormalization
    Set.InjOn f (f ⁻¹' (Set.range (actualNodalSingularι q))ᶜ) := by
  intro f a ha b _ hab
  have hs : SmoothAt q (f a) := by
    change f a ∉ Set.range (actualNodalSingularι q) at ha
    rw [actualNodalSingularι_range] at ha
    exact Classical.not_not.mp ha
  obtain ⟨A, r, i, hi, y, hy, hSnd⟩ := actualGenericStalkNormalization_smoothAffine_isIso q hs
  let _ := r
  let _ : IsOpenImmersion i := hi
  let _ : IsIso (pullback.snd f i) := hSnd
  let H := IsPullback.of_hasPullback f i
  obtain ⟨a', ha', hay⟩ := Scheme.exists_preimage_of_isPullback H a y hy.symm
  obtain ⟨b', hb', hby⟩ := Scheme.exists_preimage_of_isPullback H b y (hab.symm.trans hy.symm)
  have hEq : a' = b' := (pullback.snd f i).isOpenEmbedding.injective (hay.trans hby.symm)
  exact ha'.symm.trans (hEq ▸ hb')

end WP.AlgebraicGeometry.MarkedCurves
