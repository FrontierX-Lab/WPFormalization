import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleProjectiveMap
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineZeroFibreCartierPoint

/-! Scheme-theoretic simple-pole fibre on the original curve and affine tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole

variable {T S X Z : Scheme.{0}} {σ : S ⟶ X} [IsClosedImmersion σ]

private theorem chart_ker (U : X.affineOpens) (j : S ⟶ U.val.toScheme)
    (he : j ≫ U.val.ι = σ) :
    RingHom.ker j.appTop.hom = (σ.ker.ideal U).map U.val.topIso.inv.hom := by
  have hTop : σ ⁻¹ᵁ U.val = ⊤ := by rw [← he]; simp
  have hLE : U.val.ι.appLE U.val ⊤ (by simp) = U.val.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr
  have hMap : σ.appLE U.val ⊤ hTop.ge = U.val.topIso.inv ≫ j.appTop := by
    have hc := Scheme.Hom.appLE_comp_appLE j U.val.ι U.val ⊤ ⊤ (by simp) (by simp)
    rw [hLE] at hc
    subst σ
    have hjTop : j.appLE ⊤ ⊤ (by simp) = j.appTop := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact hc.symm.trans (congrArg (fun k => U.val.topIso.inv ≫ k) hjTop)
  have hk : σ.ker.ideal U = RingHom.ker (U.val.topIso.inv ≫ j.appTop).hom := by
    rw [Scheme.Hom.ker_apply, ← hMap, Scheme.Hom.appLE, CommRingCat.hom_comp]
    apply (RingHom.ker_comp_of_injective _ _).symm
    let e := (eqToIso hTop).op
    have heq : (homOfLE hTop.ge).op = e.inv := Subsingleton.elim _ _
    rw [heq]
    exact (ConcreteCategory.bijective_of_isIso (S.presheaf.mapIso e).inv).1
  rw [hk, CommRingCat.hom_comp, ← RingHom.comap_ker,
    Ideal.map_comap_of_surjective U.val.topIso.inv.hom
      U.val.topIso.commRingCatIsoToRingEquiv.symm.surjective]

variable {W : X.Opens} (s : ActualMarkSimplePole σ W)
    {i : Z ⟶ X} {j : T ⟶ Z} {b : T ⟶ S}

set_option maxHeartbeats 2100000 in
-- Restriction to the literal affine chart and pullback to the test preserve the marked ideal.
/-- On any affine test the pulled-back parameter still defines the entire
scheme-theoretic inverse image of the mark. -/
theorem pulledBackGenerator (H : IsPullback j b i σ)
    (hU : IsAffineOpen (i ⁻¹ᵁ s.U.val)) :
    j.ker.ideal ⟨i ⁻¹ᵁ s.U.val, hU⟩ = Ideal.span {i.app s.U.val s.t} := by
  let U := s.U.val
  let V : Z.affineOpens := ⟨i ⁻¹ᵁ U,hU⟩
  let : IsAffine U.toScheme := s.U.property
  let : IsAffine V.val.toScheme := hU
  let : IsClosedImmersion j := by
    rw [← H.isoPullback_hom_fst]
    infer_instance
  have ht : Set.range σ ⊆ Set.range U.ι := by rw [U.range_ι]; exact s.covers
  let τ := IsOpenImmersion.lift U.ι σ ht
  have hτ : τ ≫ U.ι = σ := IsOpenImmersion.lift_fac _ _ _
  let : IsClosedImmersion τ := by
    let : IsClosedImmersion (τ ≫ U.ι) := hτ.symm ▸ inferInstanceAs (IsClosedImmersion σ)
    exact IsClosedImmersion.of_comp _ U.ι
  have hj : Set.range j ⊆ Set.range V.val.ι := by
    rw [V.val.range_ι]
    rintro _ ⟨z,rfl⟩
    change (j ≫ i) z ∈ U
    rw [H.w]
    exact s.covers (Set.mem_range_self (b z))
  let a := IsOpenImmersion.lift V.val.ι j hj
  have ha : a ≫ V.val.ι = j := IsOpenImmersion.lift_fac _ _ _
  let m := i ∣_ U
  have hm : a ≫ m = b ≫ τ := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, Category.assoc, hτ, morphismRestrict_ι, ← Category.assoc, ha, H.w]
  have H' : IsPullback a b m τ := by
    have HR : IsPullback (a ≫ V.val.ι) b i (τ ≫ U.ι) := by rw [ha,hτ]; exact H
    exact HR.of_right hm (isPullback_morphismRestrict i U).flip
  let : IsClosedImmersion a := by
    rw [← H'.isoPullback_hom_fst]
    infer_instance
  have hp : a.ker = τ.ker.comap m := by
    rw [← H'.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion τ m
  have htU : τ.ker.ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {U.topIso.inv s.t} := by
    rw [τ.ker_apply]
    change RingHom.ker τ.appTop.hom = _
    rw [chart_ker s.U τ hτ, s.generator, Ideal.map_span, Set.image_singleton]
  have hV := affinePrincipalIdeal_comap_top m τ.ker (U.topIso.inv s.t) htU
  rw [← hp, a.ker_apply] at hV
  change RingHom.ker a.appTop.hom = _ at hV
  have hmap : U.topIso.inv ≫ m.appTop = i.app U ≫ V.val.topIso.inv := by
    unfold m
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop,
      Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc, Scheme.Hom.appLE_eq_app]
  have ha' : m.appTop (U.topIso.inv s.t) = V.val.topIso.inv (i.app U s.t) := by
    exact ConcreteCategory.congr_hom hmap _
  rw [chart_ker V a ha, ha'] at hV
  apply (Ideal.relIsoOfBijective V.val.topIso.inv.hom
    V.val.topIso.commRingCatIsoToRingEquiv.symm.bijective).symm.injective
  change (j.ker.ideal V).map V.val.topIso.inv.hom =
    (Ideal.span {i.app U s.t}).map V.val.topIso.inv.hom
  rw [hV, Ideal.map_span, Set.image_singleton]

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole
