import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationOnWholeSmoothLocus

/-! A map missing the new node on generic points lifts from the genuine normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

local notation "D" => (P.f.equalizer P.l)
local notation "p" => Spec.algebraMap D P.ring
local notation "z" => actualPinchOriginResidue P.f P.l

open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite

private theorem generic_avoids [IsReduced Z] (c : Z ⟶ P.Y)
    (h : ∀ y : genericPoints Z, c y.val ≠ P.origin) :
    Set.range (actualGenericStalkCoproductMap Z ≫ c) ⊆ Set.range P.w := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,t,rfl⟩ := (sigmaOpenCover (actualGenericStalkSpec Z)).exists_eq x
  let _ : Field (Z.presheaf.stalk y.val) :=
    (isField_stalk_of_closure_mem_irreducibleComponents Z _ y.property).toField
  let _ : Subsingleton ↥(actualGenericStalkSpec Z y) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField _)
  change (Sigma.ι (actualGenericStalkSpec Z) y ≫ actualGenericStalkCoproductMap Z ≫ c) t ∈ _
  rw [← Category.assoc,actualGenericStalkCoproductMap,Sigma.ι_comp_desc,Scheme.Hom.comp_apply,
    @Subsingleton.elim ↥(actualGenericStalkSpec Z y) inferInstance t
      (IsLocalRing.closedPoint (Z.presheaf.stalk y.val)),
    Z.fromSpecStalk_closedPoint]
  exact P.off_origin (h y)

theorem normalized_lift [IsReduced Z] [IsNoetherian Z] (c : Z ⟶ P.Y)
    (h : ∀ y : genericPoints Z, c y.val ≠ P.origin) :
    ∃ u : (actualGenericStalkCoproductMap Z).normalization ⟶ X,
      u ≫ P.m = (actualGenericStalkCoproductMap Z).fromNormalization ≫ c := by
  let _ := P.finite
  let i := actualGenericStalkCoproductMap Z
  let v := IsOpenImmersion.lift P.w (i ≫ c) (P.generic_avoids c h)
  have hv : (v ≫ P.V.ι) ≫ P.m = i ≫ c := by
    rw [Category.assoc,P.unchanged]
    exact IsOpenImmersion.lift_fac _ _ _
  let t := pullback.lift _ _ hv
  let f := pullback.fst P.m c
  let b' := pullback.snd P.m c
  have ht : t ≫ b' = i := pullback.lift_snd _ _ _
  let r := i.normalizationDesc t b' ht.symm
  have hr : r ≫ b' = i.fromNormalization := i.normalizationDesc_comp _ _ _
  refine ⟨r ≫ f,?_⟩
  rw [Category.assoc,show f ≫ P.m = b' ≫ c from pullback.condition,← Category.assoc,hr]

theorem smooth_lift [IsReduced Z] [IsNoetherian Z] (s : Z ⟶ pt K)
    (c : Z ⟶ P.Y) (h : ∀ y : genericPoints Z, c y.val ≠ P.origin) :
    ∃ u : (actualNodalSmoothComplement s).toScheme ⟶ X,
      u ≫ P.m = (actualNodalSmoothComplement s).ι ≫ c := by
  obtain ⟨u,hu⟩ := P.normalized_lift c h
  let d := (actualGenericStalkCoproductMap Z).fromNormalization
  let j := (actualNodalSmoothComplement s).ι
  let _ : IsIso (pullback.snd d j) := actualGenericStalkNormalization_smoothLocus_isIso s
  refine ⟨inv (pullback.snd d j) ≫ pullback.fst d j ≫ u,?_⟩
  rw [Category.assoc,Category.assoc,hu,← Category.assoc (pullback.fst _ _),
    pullback.condition,Category.assoc,IsIso.inv_hom_id_assoc]

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
