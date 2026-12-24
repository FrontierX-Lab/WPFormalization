import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionMonogenicPrincipalOpens

/-! The coefficient localization of an actual finite projective-line
projection computes to the original principal-open section ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}}

private abbrev restrict {S : Scheme.{0}} {U V : S.Opens} (h : V ≤ U) : Γ(S, U) ⟶ Γ(S, V) :=
  S.presheaf.map (homOfLE h).op

private theorem inclusion_appLE_top {S : Scheme.{0}} {U V : S.Opens} (h : V ≤ U) :
    V.ι.appLE U ⊤ (fun x _ => h x.property) ≫ V.topIso.hom = restrict h := by
  simp only [Scheme.Opens.ι, Scheme.ofRestrict_appLE, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  rfl

/-- The actual target affine basic-open ring is its literal
coefficient localization. -/
def actualAffineBasicOpenCoefficientEquiv (U : Y.Opens) (hU : IsAffineOpen U) (r : Γ(Y, U)) :
    let D := Y.basicOpen r
    letI : Algebra Γ(Y, U) Γ(Y, D) := (restrict (Y.basicOpen_le r)).hom.toAlgebra
    Localization.Away r ≃ₐ[Γ(Y, U)] Γ(Y, D) := by
  let D := Y.basicOpen r
  let : Algebra Γ(Y, U) Γ(Y, D) := (restrict (Y.basicOpen_le r)).hom.toAlgebra
  let : IsLocalization.Away r Γ(Y, D) :=
    hU.isLocalization_of_eq_basicOpen r (homOfLE (Y.basicOpen_le r)) rfl
  exact IsLocalization.algEquiv (Submonoid.powers r) _ _

/-- Scalar action on the actual inverse image of the principal open,
through the literal coefficient localization. -/
@[instance_reducible]
def actualFinitePrincipalOpenAlgebra (f : X ⟶ Y) (U : Y.Opens)
    (hU : IsAffineOpen U) (r : Γ(Y, U)) :
    Algebra (Localization.Away r) Γ(X, f ⁻¹ᵁ Y.basicOpen r) :=
  ((f.app (Y.basicOpen r)).hom.comp
    (actualAffineBasicOpenCoefficientEquiv U hU r).toRingHom).toAlgebra

set_option maxHeartbeats 2400000 in
-- Track all four actual affine morphisms in the open-restriction pullback square.
/-- The localized coefficient algebra is the original section algebra
on the actual inverse image of the principal open. -/
def actualFinitePrincipalOpenTensorEquiv (f : X ⟶ Y) [IsFinite f]
    (U : Y.Opens) (hU : IsAffineOpen U) (r : Γ(Y, U)) :
    let D := Y.basicOpen r
    let V := f ⁻¹ᵁ U
    let W := f ⁻¹ᵁ D
    letI : Algebra Γ(Y, U) Γ(X, V) := (f.app U).hom.toAlgebra
    letI : Algebra (Localization.Away r) Γ(X, W) := actualFinitePrincipalOpenAlgebra f U hU r
    (Localization.Away r ⊗[Γ(Y, U)] Γ(X, V)) ≃ₐ[Localization.Away r] Γ(X, W) := by
  let D := Y.basicOpen r
  let V := f ⁻¹ᵁ U
  let W := f ⁻¹ᵁ D
  let R := Γ(Y, U)
  let B := Γ(X, V)
  let T := Γ(Y, D)
  let A := Γ(X, W)
  let L := CommRingCat.of (Localization.Away r)
  let τ := f ∣_ D
  have hDU : D ≤ U := Y.basicOpen_le r
  have hWV : W ≤ V := f.preimage_mono hDU
  have hU₀ : (⊤ : D.toScheme.Opens) ≤ D.ι ⁻¹ᵁ U := fun x _ => hDU x.property
  have hV₀ : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ V := fun x _ => hWV x.property
  have hW₀ : (⊤ : W.toScheme.Opens) = W.ι ⁻¹ᵁ V ⊓ τ ⁻¹ᵁ (⊤ : D.toScheme.Opens) := by
    rw [Scheme.Hom.preimage_top, inf_top_eq]
    exact hV₀.antisymm le_top
  let : Algebra R B := (f.app U).hom.toAlgebra
  let : Algebra R T := (restrict hDU).hom.toAlgebra
  let : Algebra L A := actualFinitePrincipalOpenAlgebra f U hU r
  let H : IsPullback W.ι τ f D.ι := (isPullback_morphismRestrict f D).flip
  have hD : IsAffineOpen D := hU.basicOpen r
  let : IsAffine D.toScheme := hD
  let hQ := (isIso_pushoutSection_iff H hU₀ (le_rfl : V ≤ f ⁻¹ᵁ U) hW₀).mp
    (isIso_pushoutSection_of_isAffineOpen H hU₀ le_rfl hW₀ hU (isAffineOpen_top _) (hU.preimage f))
  have hP : IsPushout (f.app U) (restrict hDU) (restrict hWV) (f.app D) := by
    refine hQ.of_iso (Iso.refl R) (Iso.refl B) D.topIso W.topIso ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (f.appLE_eq_app.trans (Category.id_comp _).symm)
    · exact (inclusion_appLE_top hDU).trans (Category.id_comp _).symm
    · exact (inclusion_appLE_top hWV).trans (Category.id_comp _).symm
    · have hApp : τ.appLE ⊤ ⊤ τ.preimage_top.ge = τ.appTop := τ.appLE_eq_app
      change τ.appLE ⊤ ⊤ τ.preimage_top.ge ≫ W.topIso.hom = D.topIso.hom ≫ f.app D
      rw [hApp]
      change (f ∣_ D).appTop ≫ W.topIso.hom = D.topIso.hom ≫ f.app D
      rw [← f.resLE_eq_morphismRestrict (U := D)]
      have hRes : (f.resLE D W le_rfl).appTop =
          D.topIso.hom ≫ f.app D ≫ W.topIso.inv :=
        (f.resLE_app_top le_rfl).trans
          (congrArg (fun h => D.topIso.hom ≫ h ≫ W.topIso.inv) f.appLE_eq_app)
      calc
        _ = (D.topIso.hom ≫ f.app D ≫ W.topIso.inv) ≫ W.topIso.hom :=
          congrArg (fun g => g ≫ W.topIso.hom) hRes
        _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let c := actualAffineBasicOpenCoefficientEquiv U hU r
  let e := c.toRingEquiv.toCommRingCatIso
  let g : L ⟶ A := e.hom ≫ f.app D
  have hP' : IsPushout (f.app U) (CommRingCat.ofHom (algebraMap R L)) (restrict hWV) g := by
    refine hP.of_iso (Iso.refl R) (Iso.refl B) e.symm (Iso.refl A) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine Eq.trans ?_ (Category.id_comp _).symm
      apply CommRingCat.hom_ext
      exact RingHom.ext c.symm.commutes
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Iso.inv_hom_id_assoc e (f.app D)).symm
  let C := CommRingCat.isPushout_tensorProduct R L B
  let H' := hP'.flip
  let m := C.isoIsPushout _ _ H'
  refine { __ := m.commRingCatIsoToRingEquiv, commutes' := fun t => ?_ }
  change m.hom (t ⊗ₜ[R] 1) = g t
  exact congrArg (fun h : L ⟶ A => h t) (C.inl_isoIsPushout_hom _ _ H')

/-- A nonzero original affine residue really places the original point
inside the actual principal open. -/
theorem mem_actualAffineBasicOpen_of_residue_ne_zero (U : Y.Opens) (y : Y) (hy : y ∈ U)
    (r : Γ(Y, U)) (hr : actualAffineFibreResidueMap U y hy r ≠ 0) : y ∈ Y.basicOpen r := by
  let k := Y.residueField y
  let g := Y.fromSpecResidueField y
  have hle : (⊤ : (Spec k).Opens) ≤ g ⁻¹ᵁ U := fun t _ => by
    change Y.fromSpecResidueField y t ∈ U
    rwa [Y.fromSpecResidueField_apply]
  let s := g.appLE U ⊤ hle r
  have hs : IsUnit s := by
    let e := (Scheme.ΓSpecIso k).commRingCatIsoToRingEquiv
    have h : IsUnit (e s) := isUnit_iff_ne_zero.mpr hr
    exact h.of_map e
  have hB := Scheme.basicOpen_appLE g ⊤ U hle r
  change (Spec k).basicOpen s = (⊤ : (Spec k).Opens) ⊓ g ⁻¹ᵁ Y.basicOpen r at hB
  rw [Scheme.basicOpen_of_isUnit (Spec k) hs, top_inf_eq] at hB
  have hmem : (IsLocalRing.closedPoint k) ∈ g ⁻¹ᵁ Y.basicOpen r := hB.le (Set.mem_univ _)
  change Y.fromSpecResidueField y (IsLocalRing.closedPoint k) ∈ Y.basicOpen r at hmem
  rwa [Y.fromSpecResidueField_apply] at hmem

end WP.AlgebraicGeometry.MarkedCurves
