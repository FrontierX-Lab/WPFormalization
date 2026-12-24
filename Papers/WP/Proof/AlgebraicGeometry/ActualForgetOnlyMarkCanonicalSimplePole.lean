import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalOpenCechExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierAffineRefinementInsideOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionIdealComplement
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalNativeH1

/-! A normalized simple pole on the original marked curve over an affine
neighborhood in its canonical contraction, including nonreduced local bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev res {X : Scheme.{0}} {V W : X.Opens} (h : W ≤ V) :=
  openCoefficientRestriction (X := X) h

private theorem res_res {X : Scheme.{0}} {U V W : X.Opens} (k : W ≤ V) (h : V ≤ U)
    (z : Γ(X, U)) : res k (res h z) = res (k.trans h) z := by
  unfold res
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

/-- A function off the section with principal part exactly the reciprocal
of a regular local equation of the original Cartier ideal. -/
structure ActualMarkSimplePole {B X : Scheme.{0}} (σ : B ⟶ X) [IsClosedImmersion σ]
    (W : X.Opens) where
  U : X.affineOpens
  inside : U.val ≤ W
  covers : Set.range σ ⊆ (U.val : Set X)
  t : Γ(X, U.val)
  regular : IsRegular t
  generator : σ.ker.ideal U = Ideal.span {t}
  basic : X.basicOpen t = U.val ⊓ actualSectionComplement σ
  a : Γ(X, U.val)
  f : Γ(X, W ⊓ actualSectionComplement σ)
  pole : res (inf_le_left : U.val ⊓ actualSectionComplement σ ≤ U.val) t *
      res (inf_le_inf_right (actualSectionComplement σ) inside) f =
    res (inf_le_left : U.val ⊓ actualSectionComplement σ ≤ U.val) (1 + t * a)

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g m : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev σ := F.prestable.marks 0
private abbrev p := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

omit [IsNoetherianRing R] [Algebra ℂ R] in
private theorem poleChart {W : (X F).Opens} (hw : σ F (IsLocalRing.closedPoint R) ∈ W) :
    letI := stableMarked_section_isClosedImmersion F 0
    ∃ (U : (X F).affineOpens) (t : Γ(X F, U.val)), U.val ≤ W ∧
      Set.range (σ F) ⊆ (U.val : Set (X F)) ∧
      (σ F).ker.ideal U = Ideal.span {t} ∧ IsRegular t ∧
      (X F).basicOpen t = U.val ⊓ actualSectionComplement (σ F) := by
  let : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  obtain ⟨U,t,hU,hi,hg,hr⟩ := exists_actualCartierAffineRefinementInsideOpen (σ F).ker
    (actualStableMarkedIdeal_effectiveCartier_over_any_base F 0) hw
  refine ⟨U,t,hi,?_,hg,hr,?_⟩
  · rintro _ ⟨x,rfl⟩
    change x ∈ (σ F) ⁻¹ᵁ U.val
    rw [Scheme.preimage_eq_top_of_closedPoint_mem (σ F) hU]
    trivial
  · have he := (σ F).ker.coe_support_inter U
    rw [hg, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, Scheme.Hom.support_ker,
      (σ F).isClosedEmbedding.isClosed_range.closure_eq] at he
    apply Opens.ext
    ext x
    constructor
    · intro hx
      have hxu := (X F).basicOpen_le t hx
      refine ⟨hxu, fun h => ?_⟩
      exact ((he ▸ (show x ∈ Set.range (σ F) ∩ U.val from ⟨h,hxu⟩)).1) hx
    · rintro ⟨hxu,hx⟩
      by_contra h
      have hm : x ∈ Set.range (σ F) ∩ U.val :=
        he.symm ▸ (show x ∈ (↑((X F).basicOpen t) : Set (X F))ᶜ ∩ U.val from ⟨h,hxu⟩)
      exact hx hm.1

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev hunit (i j : Fin m) : IsUnit (u F O A i j) :=
  (actualOpenFrameTransition O A i j).isUnit
private abbrev G := actualAffineSectionRing_grade (p F) O (u F O A)
private abbrev a := actualAffineSectionProj_generatedMap O (u F O A) (p F) (hunit F O A)

set_option maxRecDepth 4300 in
set_option maxHeartbeats 4300000 in
-- A high canonical section makes the overlap correction regular on a saturated neighborhood.
/-- Over a local Noetherian complex base there is a true normalized simple
pole on the preimage of an affine open of the actual canonical image. -/
theorem actualForgetOnlyMarkCanonical_exists_simplePole
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    letI := stableMarked_section_isClosedImmersion F 0
    let c := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
    ∃ B : (a F O A).image.affineOpens, Nonempty (ActualMarkSimplePole (σ F) (c ⁻¹ᵁ B.val)) := by
  let : IsClosedImmersion (σ F) := stableMarked_section_isClosedImmersion F 0
  let c := actualForgetOnlyMarkCanonical_globalImageMap F O A hO hAff hRange
  have hGen := (actualZariskiLineSectionProj_generatedOpen_eq_top_iff O (u F O A)).mp
    (actualForgetOnlyMarkCanonical_generatedOpen_eq_top F O A hO hAff hRange)
  obtain ⟨n,hn⟩ := actualForgetOnlyMarkCanonicalPower_nativeH1_zero_of_genusAtLeastTwo
    F O A hRange hO hAff
  obtain ⟨d,hd,hdn,s,hs⟩ := exists_actualZariskiLinePowerSections_nonvanishing_ge O (u F O A)
    hGen (σ F (IsLocalRing.closedPoint R)) n
  let W := actualZariskiLinePowerSections_nonvanishing O (u F O A) s
  let z := actualAffineSectionRing_gradeInclusion (p F) O (u F O A) d s
  have hz : z ∈ G F O A d := ⟨s,rfl⟩
  let B : (a F O A).image.affineOpens :=
    ⟨(a F O A).imageι ⁻¹ᵁ Proj.basicOpen (G F O A) z,
      (Proj.isAffineOpen_basicOpen (G F O A) z hz hd).preimage _⟩
  have hW : c ⁻¹ᵁ B.val = W := by
    obtain ⟨_,_,he,_,_⟩ := actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over
      F O A hO hAff hRange
    change c ⁻¹ᵁ ((a F O A).imageι ⁻¹ᵁ Proj.basicOpen (G F O A) z) = W
    rw [← Scheme.Hom.comp_preimage, he]
    exact actualForgetOnlyMarkCanonical_globalComparison_preimage_positive F O A hO hAff hRange s hd
  refine ⟨B,?_⟩
  change Nonempty (ActualMarkSimplePole (σ F) (c ⁻¹ᵁ B.val))
  rw [hW]
  obtain ⟨U,t,hi,hU,hg,hr,hb⟩ := poleChart F (W := W) hs
  let V := actualSectionComplement (σ F)
  have hc : U.val ⊔ V = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ Set.range (σ F)
    · exact Or.inl (hU hx)
    · exact Or.inr hx
  let D := U.val ⊓ V
  let tD := res (inf_le_left : D ≤ U.val) t
  have ht : IsUnit tD := by
    have hk : D ≤ (X F).basicOpen t := hb.ge
    have e := ((X F).toRingedSpace.isUnit_res_basicOpen t).map (res hk)
    change IsUnit (res hk (res ((X F).basicOpen_le t) t)) at e
    rw [← RingHom.comp_apply, res, res, ← openCoefficientRestriction_trans] at e
    exact e
  let v := ht.unit
  obtain ⟨b,f,he⟩ := actualZariskiLinePowerSection_split_on_nonvanishing
    (p F) O (u F O A) hO (hunit F O A) s (hn d hdn) U.val V hc (v.inv : Γ(X F, D))
  let k : U.val ≤ W ⊓ U.val := le_inf hi le_rfl
  let l : D ≤ W ⊓ D := le_inf (inf_le_left.trans hi) le_rfl
  let b' := res k b
  refine ⟨⟨U,hi,hU,t,hr,hg,hb,b',f,?_⟩⟩
  change res (inf_le_inf_left W (inf_le_right : D ≤ V)) f -
    res (inf_le_inf_left W (inf_le_left : D ≤ U.val)) b =
      res (inf_le_right : W ⊓ D ≤ D) (v.inv : Γ(X F, D)) at he
  have h := congrArg (res l) he
  rw [map_sub, res_res, res_res, res_res] at h
  rw [show res (l.trans (inf_le_right : W ⊓ D ≤ D)) = RingHom.id _ from
    openCoefficientRestriction_refl] at h
  have h' : res (inf_le_inf_right V hi) f - res (inf_le_left : D ≤ U.val) b' =
      (v.inv : Γ(X F, D)) := by
    dsimp only [b',res]
    rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]
    exact h
  have e := congrArg (tD * ·) (sub_eq_iff_eq_add.mp h')
  rw [mul_add, show tD * (v.inv : Γ(X F, D)) = 1 from v.val_inv] at e
  rw [map_add, map_one, map_mul]
  exact e

end WP.AlgebraicGeometry.MarkedCurves
