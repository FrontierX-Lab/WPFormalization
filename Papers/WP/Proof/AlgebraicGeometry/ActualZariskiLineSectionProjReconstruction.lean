import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineNonvanishing

/-! The original scheme is recovered from its section Proj when the
positive section opens are affine and cover the scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace DirectSum
open HomogeneousIdeal

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualZariskiLineSectionRing O u
local notation "G" => actualZariskiLineSectionRing_grade O u
local notation "Grade" => actualZariskiLinePowerSections O u

private abbrev Index := Σ d : PNat, Grade d
private def coefficient (a : Index O u) : A :=
  actualZariskiLineSectionRing_gradeInclusion O u a.1 a.2
private theorem coefficient_mem (a : Index O u) : coefficient O u a ∈ G a.1 := ⟨a.2, rfl⟩
private abbrev Y := Proj G
private abbrev Xopen (a : Index O u) := actualZariskiLinePowerSections_nonvanishing O u a.2
private abbrev Yopen (a : Index O u) := Proj.basicOpen G (coefficient O u a)
private abbrev C (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev J (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)

private theorem positive_span :
    (HomogeneousIdeal.irrelevant G).toIdeal ≤ Ideal.span (Set.range (coefficient O u)) := by
  classical
  intro z hz
  rw [← DirectSum.sum_support_decompose G z]
  refine Ideal.sum_mem _ fun c hc => if hc0 : c = 0 then ?_ else ?_
  · convert! Ideal.zero_mem _
    subst c
    exact hz
  · let r := DirectSum.decompose G z c
    let s := (actualZariskiLineSectionRing_gradeEquiv O u c).symm r
    let h : 0 < c := Nat.pos_iff_ne_zero.mpr hc0
    apply Ideal.subset_span
    refine ⟨⟨⟨c,h⟩,s⟩, ?_⟩
    exact congrArg Subtype.val
      ((actualZariskiLineSectionRing_gradeEquiv O u c).apply_symm_apply r)

private def targetCover : (Y O u).OpenCover :=
  Scheme.Cover.mkOfCovers (Index O u) (fun a => (Yopen O u a).toScheme)
    (fun a => (Yopen O u a).ι)
    (by
      intro y
      have h := Proj.iSup_basicOpen_eq_top G (coefficient O u) (positive_span O u)
      obtain ⟨a,ha⟩ := Opens.mem_iSup.mp (h.ge (Set.mem_univ y))
      exact ⟨a, ⟨⟨y,ha⟩, rfl⟩⟩)
    (fun _ => inferInstance)

private def sourceCover (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) :
    X.OpenCover :=
  Scheme.Cover.mkOfCovers (Index O u) (fun a => (Xopen O u a).toScheme)
    (fun a => (Xopen O u a).ι)
    (by
      intro x
      obtain ⟨d,hd,s,i,hi⟩ := hcover x
      exact ⟨⟨⟨d,hd⟩,s⟩, ⟨⟨x, Opens.mem_iSup.mpr ⟨i,hi⟩⟩, rfl⟩⟩)
    (fun _ => inferInstance)

private def product (a b : Index O u) : Index O u :=
  ⟨⟨a.1 + b.1, Nat.add_pos_left a.1.2 b.1⟩,
    actualZariskiLinePowerSections_mul O u a.2 b.2⟩

private theorem coefficient_product (a b : Index O u) :
    coefficient O u (product O u a b) = coefficient O u a * coefficient O u b :=
  (actualZariskiLineSectionRing_of_mul_of O u a.2 b.2).symm

private theorem product_open (a b : Index O u) :
    Yopen O u (product O u a b) = Yopen O u a ⊓ Yopen O u b := by
  change Proj.basicOpen G (coefficient O u (product O u a b)) = _
  rw [coefficient_product, Proj.basicOpen_mul]

private theorem productOpen_le_left (a b : Index O u) :
    Xopen O u (product O u a b) ≤ Xopen O u a := by
  apply iSup_le
  intro i
  exact (actualZariskiLinePowerSections_chartOpen_mul O u a.2 b.2 i).le.trans
    (inf_le_left.trans (le_iSup (actualZariskiLinePowerSections_chartOpen O u a.2) i))

private theorem productOpen_le_right (a b : Index O u) :
    Xopen O u (product O u a b) ≤ Xopen O u b := by
  apply iSup_le
  intro i
  exact (actualZariskiLinePowerSections_chartOpen_mul O u a.2 b.2 i).le.trans
    (inf_le_right.trans (le_iSup (actualZariskiLinePowerSections_chartOpen O u b.2) i))

variable [Finite ι]

private abbrev FramesAffine := ∀ i, IsAffineOpen (C O i)
private abbrev OverlapsAffine := ∀ i j, IsAffineOpen (J O i j)
private abbrev TransitionUnits := ∀ i j, IsUnit (u i j)
private abbrev PositiveOpensAffine := ∀ a : Index O u, IsAffineOpen (Xopen O u a)

private def onOpen (ha : FramesAffine O) (hb : OverlapsAffine O)
    (hu : TransitionUnits O u) (hW : PositiveOpensAffine O u) (a : Index O u) :
    (Xopen O u a).toScheme ≅ (Yopen O u a).toScheme :=
  actualZariskiLineSectionProj_affineNonvanishingIso O u a.2 a.1.2 ha hb hu (hW a)

private theorem onOpen_forward (ha : FramesAffine O) (hb : OverlapsAffine O)
    (hu : TransitionUnits O u) (hW : PositiveOpensAffine O u)
    (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) (a : Index O u) :
    (onOpen O u ha hb hu hW a).hom ≫ (Yopen O u a).ι =
      (Xopen O u a).ι ≫ actualZariskiLineSectionProj_comparison O u hu hcover :=
  ((actualZariskiLineSectionProj_comparison_nonvanishing O u a.2 a.1.2 hu hcover).trans
    (actualZariskiLineSectionProj_nonvanishingMap_eq_affineIso O u a.2 a.1.2 ha hb hu (hW a))).symm

private theorem inverse_restrict (ha : FramesAffine O) (hb : OverlapsAffine O)
    (hu : TransitionUnits O u) (hW : PositiveOpensAffine O u)
    (hcover : actualZariskiLineSectionProj_hasPositiveCover O u)
    {a b : Index O u} (hx : Xopen O u a ≤ Xopen O u b) (hy : Yopen O u a ≤ Yopen O u b) :
    (Y O u).homOfLE hy ≫ (onOpen O u ha hb hu hW b).inv ≫ (Xopen O u b).ι =
      (onOpen O u ha hb hu hW a).inv ≫ (Xopen O u a).ι := by
  let Ea := onOpen O u ha hb hu hW a
  let Eb := onOpen O u ha hb hu hW b
  have h : Ea.hom ≫ (Y O u).homOfLE hy = X.homOfLE hx ≫ Eb.hom := by
    apply (cancel_mono (Yopen O u b).ι).mp
    rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι,
      onOpen_forward O u ha hb hu hW hcover b, ← Category.assoc, Scheme.homOfLE_ι]
    exact onOpen_forward O u ha hb hu hW hcover a
  apply (cancel_epi Ea.hom).mp
  rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id_assoc,
    Scheme.homOfLE_ι, Iso.hom_inv_id_assoc]

private def comparisonInv (ha : FramesAffine O) (hb : OverlapsAffine O)
    (hu : TransitionUnits O u) (hW : PositiveOpensAffine O u)
    (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) : Y O u ⟶ X :=
  (targetCover O u).glueMorphisms
    (fun a => (onOpen O u ha hb hu hW a).inv ≫ (Xopen O u a).ι) (by
      intro a b
      let T := isPullback_opens_inf (Yopen O u a) (Yopen O u b)
      let e := (Y O u).isoOfEq (product_open O u a b) ≪≫ T.isoPullback
      apply (cancel_epi e.hom).mp
      have left : e.hom ≫ pullback.fst ((targetCover O u).f a) ((targetCover O u).f b) =
          (Y O u).homOfLE ((product_open O u a b).le.trans inf_le_left) := by
        change ((Y O u).isoOfEq (product_open O u a b)).hom ≫ T.isoPullback.hom ≫
          pullback.fst (Yopen O u a).ι (Yopen O u b).ι = _
        rw [T.isoPullback_hom_fst]
        apply (cancel_mono (Yopen O u a).ι).mp
        rw [Category.assoc, Scheme.homOfLE_ι, Scheme.isoOfEq_hom_ι, Scheme.homOfLE_ι]
      have right : e.hom ≫ pullback.snd ((targetCover O u).f a) ((targetCover O u).f b) =
          (Y O u).homOfLE ((product_open O u a b).le.trans inf_le_right) := by
        change ((Y O u).isoOfEq (product_open O u a b)).hom ≫ T.isoPullback.hom ≫
          pullback.snd (Yopen O u a).ι (Yopen O u b).ι = _
        rw [T.isoPullback_hom_snd]
        apply (cancel_mono (Yopen O u b).ι).mp
        rw [Category.assoc, Scheme.homOfLE_ι, Scheme.isoOfEq_hom_ι, Scheme.homOfLE_ι]
      rw [← Category.assoc, ← Category.assoc e.hom, left, right,
        inverse_restrict O u ha hb hu hW hcover (productOpen_le_left O u a b),
        inverse_restrict O u ha hb hu hW hcover (productOpen_le_right O u a b)])

/-- Under the literal affine nonvanishing-cover property the original
scheme is recovered by the actual comparison to its section Proj. -/
def actualZariskiLineSectionProj_reconstruction (ha : FramesAffine O) (hb : OverlapsAffine O)
    (hu : TransitionUnits O u) (hW : PositiveOpensAffine O u)
    (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) : X ≅ Y O u where
  hom := actualZariskiLineSectionProj_comparison O u hu hcover
  inv := comparisonInv O u ha hb hu hW hcover
  hom_inv_id := by
    apply (sourceCover O u hcover).hom_ext
    intro a
    change (Xopen O u a).ι ≫ _ = (Xopen O u a).ι ≫ _
    rw [← Category.assoc, ← onOpen_forward O u ha hb hu hW hcover a, Category.assoc,
      Category.comp_id]
    have h : (Yopen O u a).ι ≫ comparisonInv O u ha hb hu hW hcover =
        (onOpen O u ha hb hu hW a).inv ≫ (Xopen O u a).ι := by
      unfold comparisonInv
      exact (targetCover O u).ι_glueMorphisms _ _ a
    rw [h, Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply (targetCover O u).hom_ext
    intro a
    change (Yopen O u a).ι ≫ _ = (Yopen O u a).ι ≫ _
    rw [← Category.assoc, Category.comp_id]
    have h : (Yopen O u a).ι ≫ comparisonInv O u ha hb hu hW hcover =
        (onOpen O u ha hb hu hW a).inv ≫ (Xopen O u a).ι := by
      unfold comparisonInv
      exact (targetCover O u).ι_glueMorphisms _ _ a
    rw [h, Category.assoc, ← onOpen_forward O u ha hb hu hW hcover a, Iso.inv_hom_id_assoc]

/-- The reconstruction is an isomorphism over the same original
spectrum of global functions. -/
theorem actualZariskiLineSectionProj_reconstruction_over (ha : FramesAffine O)
    (hb : OverlapsAffine O) (hu : TransitionUnits O u) (hW : PositiveOpensAffine O u)
    (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) :
    (actualZariskiLineSectionProj_reconstruction O u ha hb hu hW hcover).hom ≫
      gradedProjToCoefficients G = X.toSpecΓ :=
  actualZariskiLineSectionProj_comparison_over O u hu hcover

end WP.AlgebraicGeometry
