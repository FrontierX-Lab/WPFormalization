import Papers.WP.Proof.AlgebraicGeometry.ActualValuationEtaleSection
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRegularMarks

/-! Sections through prescribed smooth residue points of an algebraically closed valuation base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open IsLocalRing
local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
variable (K : Type) [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
local notation "k" => ResidueField V
local notation "b" => Spec.algebraMap V (ResidueField V)

omit [IsDomain V] [ValuationRing V] in
private theorem affine_lift [IsLocalRing V] {d : ℕ}
    (a : pt (ResidueField V) ⟶ pt (MvPolynomial (Fin d) V))
    (ha : a ≫ Spec.algebraMap V (MvPolynomial (Fin d) V) = b) :
    ∃ u : pt V ⟶ pt (MvPolynomial (Fin d) V), u ≫ Spec.algebraMap V (MvPolynomial (Fin d) V)
      = 𝟙 _ ∧ b ≫ u = a := by
  let f := (Spec.preimage a).hom
  have he : f.comp (algebraMap V (MvPolynomial (Fin d) V)) = residue V := by
    have h := ha
    unfold Spec.algebraMap at h
    rw [← Spec.map_preimage a, ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  choose c hc using fun i => residue_surjective (R := V) (f (MvPolynomial.X i))
  let u := MvPolynomial.eval c
  refine ⟨Spec.map (CommRingCat.ofHom u), ?_, ?_⟩
  · rw [Spec.algebraMap, ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x =>
      MvPolynomial.eval_C x))
  · rw [Spec.algebraMap, ← Spec.map_comp, ← Spec.map_preimage a]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    change (residue V).comp u = f
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply, show u (MvPolynomial.C x) = x from MvPolynomial.eval_C _]
      exact (DFunLike.congr_fun he x).symm
    · intro i
      rw [RingHom.comp_apply, show u (MvPolynomial.X i) = c i from MvPolynomial.eval_X _]
      exact hc i

include K in
theorem smooth_lift {X : Scheme.{0}} (p : X ⟶ pt V) [Smooth p]
    (x : pt (ResidueField V) ⟶ X) (hp : x ≫ p = b) :
    ∃ s : pt V ⟶ X, s ≫ p = 𝟙 _ ∧ s (closedPoint V) = x (closedPoint k) := by
  have hc : b (closedPoint k) = closedPoint V := comap_closedPoint (residue V)
  obtain ⟨U, _, W, hW, hx, le, h⟩ := Smooth.exists_isStandardSmooth p (x (closedPoint k))
  have htop : U = ⊤ := by
    have hu := le hx
    change (x ≫ p) (closedPoint k) ∈ U at hu
    rw [hp,hc] at hu
    exact top_unique fun v _ => (specializes_closedPoint v).mem_open U.isOpen hu
  subst U
  let R := CommRingCat.of V
  let t := (p.appLE (⊤ : (Spec R).Opens) W le).hom
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm
  have hStd : (t.comp e.toRingHom).IsStandardSmooth :=
    RingHom.isStandardSmooth_respectsIso.right t e h
  obtain ⟨d, a, ha, hEt⟩ := hStd.exists_etale_mvPolynomial
  let π := Spec.map (CommRingCat.ofHom a)
  let _ : Etale π := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hEt
  let σ := Spec.algebraMap V (MvPolynomial (Fin d) V)
  have he : π ≫ σ = hW.fromSpec ≫ p := by
    let H := isAffineOpen_top (Spec R)
    have HT : H.fromSpec = Spec.map (Scheme.ΓSpecIso R).inv := by
      apply (cancel_mono (Spec R).toSpecΓ).mp
      rw [H.fromSpec_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
      simp
    unfold π σ Spec.algebraMap
    rw [← H.SpecMap_appLE_fromSpec p hW le, HT, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext ha)
  have hr : Set.range x ⊆ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    rintro _ ⟨v,rfl⟩
    rwa [Subsingleton.elim v (closedPoint k)]
  let z := IsOpenImmersion.lift hW.fromSpec x hr
  have hz : z ≫ hW.fromSpec = x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨u,hu,hw⟩ := affine_lift (z ≫ π) (by rw [Category.assoc, he, ← Category.assoc, hz,hp])
  let v := pullback.lift z (b) hw.symm
  let j := pullback.fst π u
  let r := pullback.snd π u
  have hv : r (v (closedPoint k)) = closedPoint V := by
    rw [← Scheme.Hom.comp_apply, show v ≫ r = b from pullback.lift_snd _ _ _,hc]
  obtain ⟨w,hw',hx'⟩ := HenselianValuation.section_at K r _ hv
  refine ⟨w ≫ j ≫ hW.fromSpec, ?_, ?_⟩
  · rw [Category.assoc,Category.assoc,← he,← Category.assoc j,
      show j ≫ π = r ≫ u from pullback.condition, Category.assoc,hu,Category.comp_id, hw']
  · rw [Scheme.Hom.comp_apply, hx', ← Scheme.Hom.comp_apply, ← Category.assoc,
      show v ≫ j = z from pullback.lift_fst _ _ _, hz]

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary
