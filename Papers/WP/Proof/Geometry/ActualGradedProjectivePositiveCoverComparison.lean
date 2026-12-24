import Papers.WP.Proof.Geometry.ActualGradedProjectiveMixedRatios
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-! The actual positive lines obtained from two covers of one Proj by
degree-one coordinates are canonically isomorphic via their mixed ratios. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Gluing WP.Geometry.OriginalExtAmbientTwist

namespace WP.Geometry.ProjectiveConicO1

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G] (x y : Fin 3 → A)
variable (hx : ∀ i, x i ∈ G 1) (hy : ∀ i, y i ∈ G 1)

private abbrev refinedOpen (ij : Fin 3 × Fin 3) :=
  coordinateOpen G x ij.1 ⊓ coordinateOpen G y ij.2

private abbrev positiveFrame (W : (Proj G).Opens) (i : Fin 3) (hW : W ≤ coordinateOpen G x i) :=
  ThreeChartFrames.frameOn (Proj G) (coordinateOpen G x) (positiveUnit G x hx)
    (positiveUnit_cocycle G x hx) W i hW

private def localPositiveComparison (ij : Fin 3 × Fin 3) :
    (positiveSheaf G x hx).over (refinedOpen G x y ij) ≅
      (positiveSheaf G y hy).over (refinedOpen G x y ij) where
  hom := ((mixedRatioUnit G (x ij.1) (y ij.2) (hx ij.1) (hy ij.2))⁻¹).val •
    ((positiveFrame G x hx _ ij.1 inf_le_left).hom ≫
      (positiveFrame G y hy _ ij.2 inf_le_right).inv)
  inv := (mixedRatioUnit G (x ij.1) (y ij.2) (hx ij.1) (hy ij.2)).val •
    ((positiveFrame G y hy _ ij.2 inf_le_right).hom ≫
      (positiveFrame G x hx _ ij.1 inf_le_left).inv)
  hom_inv_id := by
    rw [FrameTransport.smul_comp, FrameTransport.comp_smul, smul_smul, Units.inv_mul]
    simp only [one_smul, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  inv_hom_id := by
    rw [FrameTransport.smul_comp, FrameTransport.comp_smul, smul_smul, Units.mul_inv]
    simp only [one_smul, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

private theorem localPositiveComparison_restrict (ij : Fin 3 × Fin 3)
    (W : (Proj G).Opens) (h : W ≤ refinedOpen G x y ij) :
    restrict (Proj G) (positiveSheaf G x hx) (positiveSheaf G y hy) h
        (localPositiveComparison G x y hx hy ij).hom =
      mixedRatioOn G W (y ij.2) (x ij.1) (hy ij.2) (hx ij.1) (h.trans inf_le_right) •
        ((positiveFrame G x hx W ij.1 (h.trans inf_le_left)).hom ≫
          (positiveFrame G y hy W ij.2 (h.trans inf_le_right)).inv) := by
  simp only [localPositiveComparison, restrict_smul, restrict_compose, positiveFrame,
    ThreeChartFrames.frameOn, restrictedFrame, restrict_comp]
  exact congrArg (fun r => r • _) (mixedRatioOn_restrict G h _ _ _ _ inf_le_right)

private theorem localPositiveComparison_compatible (ij kl : Fin 3 × Fin 3) :
    restrict (Proj G) (positiveSheaf G x hx) (positiveSheaf G y hy)
        (inf_le_left : refinedOpen G x y ij ⊓ refinedOpen G x y kl ≤ refinedOpen G x y ij)
        (localPositiveComparison G x y hx hy ij).hom =
      restrict (Proj G) (positiveSheaf G x hx) (positiveSheaf G y hy)
        (inf_le_right : refinedOpen G x y ij ⊓ refinedOpen G x y kl ≤ refinedOpen G x y kl)
        (localPositiveComparison G x y hx hy kl).hom := by
  let W := refinedOpen G x y ij ⊓ refinedOpen G x y kl
  let hi : W ≤ coordinateOpen G x ij.1 := inf_le_left.trans inf_le_left
  let hj : W ≤ coordinateOpen G y ij.2 := inf_le_left.trans inf_le_right
  let hk : W ≤ coordinateOpen G x kl.1 := inf_le_right.trans inf_le_left
  let hl : W ≤ coordinateOpen G y kl.2 := inf_le_right.trans inf_le_right
  rw [localPositiveComparison_restrict, localPositiveComparison_restrict]
  change _ = mixedRatioOn G W (y kl.2) (x kl.1) (hy kl.2) (hx kl.1) hl •
    ((positiveFrame G x hx W kl.1 hk).hom ≫ (positiveFrame G y hy W kl.2 hl).inv)
  have he := ThreeChartFrames.frameOn_hom_change (Proj G) (coordinateOpen G x)
    (positiveUnit G x hx) (positiveUnit_cocycle G x hx) W ij.1 kl.1 hi hk
  have hf := ThreeChartFrames.frameOn_inv_change (Proj G) (coordinateOpen G y)
    (positiveUnit G y hy) (positiveUnit_cocycle G y hy) W ij.2 kl.2 hj hl
  rw [positiveMultiplier] at he hf
  change (positiveFrame G x hx W kl.1 hk).hom = _ at he
  change (positiveFrame G y hy W kl.2 hl).inv = _ at hf
  rw [he, hf, FrameTransport.smul_comp, FrameTransport.comp_smul, smul_smul, smul_smul]
  congr 1
  change mixedRatioOn G W (y ij.2) (x ij.1) (hy ij.2) (hx ij.1) hj =
    (mixedRatioOn G W (y kl.2) (x kl.1) (hy kl.2) (hx kl.1) hl *
      mixedRatioOn G W (x kl.1) (x ij.1) (hx kl.1) (hx ij.1) hk) *
    mixedRatioOn G W (y ij.2) (y kl.2) (hy ij.2) (hy kl.2) hj
  calc
    _ = mixedRatioOn G W (y ij.2) (y kl.2) (hy ij.2) (hy kl.2) hj *
        (mixedRatioOn G W (y kl.2) (x kl.1) (hy kl.2) (hx kl.1) hl *
          mixedRatioOn G W (x kl.1) (x ij.1) (hx kl.1) (hx ij.1) hk) := by
      rw [mixedRatioOn_cocycle, mixedRatioOn_cocycle]
    _ = _ := by ring

/-- A single isomorphism of the actual positive lines, with the specified
mixed coordinate ratios as its restrictions. -/
theorem exists_positiveCoverComparison
    (hxCover : (⨆ i, coordinateOpen G x i) = ⊤)
    (hyCover : (⨆ i, coordinateOpen G y i) = ⊤) :
    ∃ e : positiveSheaf G x hx ≅ positiveSheaf G y hy,
      ∀ ij, e.hom.over (refinedOpen G x y ij) = (localPositiveComparison G x y hx hy ij).hom := by
  have hCover : iSup (refinedOpen G x y) = ⊤ := by
    simp only [refinedOpen, iSup_prod, ← inf_iSup_eq, hxCover, hyCover, inf_top_eq]
  exact exists_globalIso (Proj G) (positiveSheaf G x hx) (positiveSheaf G y hy)
    (refinedOpen G x y) hCover (localPositiveComparison G x y hx hy)
    (localPositiveComparison_compatible G x y hx hy)

/-- The positive comparison takes each old coordinate to its actual mixed
coefficient in the new frame on every common chart. -/
theorem positiveCoverComparison_coordinate
    (hxCover : (⨆ i, coordinateOpen G x i) = ⊤)
    (hyCover : (⨆ i, coordinateOpen G y i) = ⊤)
    (ij : Fin 3 × Fin 3) (k : Fin 3) :
    let W := refinedOpen G x y ij
    let e := (exists_positiveCoverComparison G x y hx hy hxCover hyCover).choose
    ThreeChartLineSheaf.localFrame _ _ _ (positiveUnit_cocycle G y hy) ij.2 W inf_le_right
      (e.hom.app W (ThreeChartLineSheaf.restrict _ _ _ le_top (homogeneousSection G x hx k))) =
    mixedRatioOn G W (y ij.2) (x k) (hy ij.2) (hx k) inf_le_right := by
  let W := refinedOpen G x y ij
  let e := (exists_positiveCoverComparison G x y hx hy hxCover hyCover).choose
  let a := ThreeChartLineSheaf.restrict _ _ _ (show W ≤ ⊤ from le_top)
    (homogeneousSection G x hx k)
  have hOver : e.hom.over W = (localPositiveComparison G x y hx hy ij).hom :=
    (exists_positiveCoverComparison G x y hx hy hxCover hyCover).choose_spec ij
  let c : Γ(Proj G, W) := ((mixedRatioUnit G (x ij.1) (y ij.2) (hx ij.1) (hy ij.2))⁻¹).val
  let E := positiveFrame G x hx W ij.1 inf_le_left
  let F := positiveFrame G y hy W ij.2 inf_le_right
  have he : e.hom.over W ≫ (positiveFrame G y hy W ij.2 inf_le_right).hom =
      c • (positiveFrame G x hx W ij.1 inf_le_left).hom := by
    rw [hOver]
    change (c • (E.hom ≫ F.inv)) ≫ F.hom = c • E.hom
    rw [FrameTransport.smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hv := congrArg (fun f : HomSection (Proj G) (positiveSheaf G x hx)
    (SheafOfModules.unit (Proj G).ringCatSheaf) W => f.val.app (op (Over.mk (𝟙 W))) a) he
  rw [smul_app] at hv
  change ThreeChartLineSheaf.localFrame _ _ _ (positiveUnit_cocycle G y hy) ij.2 W inf_le_right
    (e.hom.app W a) = ((Proj G).presheaf.map (𝟙 (op W)) c) *
      ThreeChartLineSheaf.localFrame _ _ _ (positiveUnit_cocycle G x hx) ij.1 W
        inf_le_left a at hv
  rw [(Proj G).presheaf.map_id (op W), CommRingCat.id_apply, homogeneousSection_local] at hv
  exact hv.trans (mixedRatioOn_cocycle G W (y ij.2) (x ij.1) (x k)
    (hy ij.2) (hx ij.1) (hx k) inf_le_right inf_le_left)

end WP.Geometry.ProjectiveConicO1
