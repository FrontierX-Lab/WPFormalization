import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange

/-! Every original section ring has a canonical comparison defined on its
actual open of generation by positive powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev Chart := (Σ d : ℕ, {_s : actualZariskiLinePowerSections O u d // 0 < d}) × ι

private abbrev chartOpen (a : Chart O u) : X.Opens :=
  actualZariskiLinePowerSections_chartOpen O u (d := a.1.1) a.1.2.val a.2

/-- The actual union of every original positive-degree nonvanishing chart. -/
def actualZariskiLineSectionProj_generatedOpen : X.Opens := ⨆ a : Chart O u, chartOpen O u a

private abbrev W := actualZariskiLineSectionProj_generatedOpen O u
private abbrev G := actualZariskiLineSectionRing_grade O u

/-- Pull back the full section-generated open along the actual source map. -/
theorem actualZariskiLineSectionProj_preimage_generatedOpen {Y : Scheme.{0}} (f : Y ⟶ X) :
    f ⁻¹ᵁ W O u = ⨆ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
      f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O u s := by
  ext y
  change f y ∈ W O u ↔ y ∈
    ⨆ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
      f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O u s
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨a.1.1, Opens.mem_iSup.mpr ⟨a.1.2.property,
      Opens.mem_iSup.mpr ⟨a.1.2.val, Opens.mem_iSup.mpr ⟨a.2, ha⟩⟩⟩⟩
  · intro hy
    obtain ⟨d, hd⟩ := Opens.mem_iSup.mp hy
    obtain ⟨h, hh⟩ := Opens.mem_iSup.mp hd
    obtain ⟨s, hs⟩ := Opens.mem_iSup.mp hh
    change f y ∈ actualZariskiLinePowerSections_nonvanishing O u s at hs
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hs
    exact Opens.mem_iSup.mpr ⟨(⟨d, ⟨s, h⟩⟩, i), hi⟩

private theorem chart_le (a : Chart O u) : chartOpen O u a ≤ W O u :=
  le_iSup (chartOpen O u) a

private abbrev chartι (a : Chart O u) : (chartOpen O u a).toScheme ⟶ (W O u).toScheme :=
  X.homOfLE (chart_le O u a)

private def openCover : (W O u).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers (Chart O u) (fun a => (chartOpen O u a).toScheme) (chartι O u)
    (fun x => by
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp x.property
      refine ⟨a, ⟨⟨x.val, ha⟩, ?_⟩⟩
      apply Subtype.ext
      exact X.homOfLE_apply (chart_le O u a) ⟨x.val, ha⟩)
    (fun _ => inferInstance)

private abbrev localMap (a : Chart O u) : (chartOpen O u a).toScheme ⟶ Proj (G O u) :=
  actualZariskiLineSectionProj_chartMap O u (d := a.1.1) a.1.2.val a.2 a.1.2.property

private theorem localMap_compatible (hu : ∀ i j, IsUnit (u i j)) (a b : Chart O u) :
    pullback.fst ((openCover O u).f a) ((openCover O u).f b) ≫ localMap O u a =
      pullback.snd ((openCover O u).f a) ((openCover O u).f b) ≫ localMap O u b := by
  change pullback.fst (chartι O u a) (chartι O u b) ≫ localMap O u a =
    pullback.snd (chartι O u a) (chartι O u b) ≫ localMap O u b
  let h := isPullback_opens_inf_le (chart_le O u a) (chart_le O u b)
  apply (cancel_epi h.isoPullback.hom).mp
  rw [← Category.assoc, ← Category.assoc h.isoPullback.hom,
    h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  exact actualZariskiLineSectionProj_chartMap_pair O u a.1.2.val b.1.2.val a.2 b.2
    a.1.2.property b.1.2.property (hu a.2 b.2) inf_le_left inf_le_right

/-- The actual positive section maps glue on their common open into the
Proj of the original section ring, even when that open is proper. -/
def actualZariskiLineSectionProj_generatedMap (hu : ∀ i j, IsUnit (u i j)) :
    (W O u).toScheme ⟶ Proj (G O u) :=
  (openCover O u).glueMorphisms (localMap O u) (localMap_compatible O u hu)

private theorem chart_map (hu : ∀ i j, IsUnit (u i j)) (a : Chart O u) :
    chartι O u a ≫ actualZariskiLineSectionProj_generatedMap O u hu = localMap O u a :=
  (openCover O u).ι_glueMorphisms _ _ a

/-- On each original chart the map is the actual homogeneous fraction evaluation. -/
theorem actualZariskiLineSectionProj_generatedMap_chart {d : ℕ}
    (s : actualZariskiLinePowerSections O u d) (i : ι) (hd : 0 < d)
    (hu : ∀ i j, IsUnit (u i j)) :
    X.homOfLE (chart_le O u (⟨d, ⟨s, hd⟩⟩, i)) ≫
      actualZariskiLineSectionProj_generatedMap O u hu =
    actualZariskiLineSectionProj_chartMap O u s i hd :=
  chart_map O u hu (⟨d, ⟨s, hd⟩⟩, i)

/-- Every positive standard open of the original Proj pulls back to the
restriction of its original nonvanishing open on the generated domain. -/
theorem actualZariskiLineSectionProj_generatedMap_preimage {d : ℕ}
    (t : actualZariskiLinePowerSections O u d) (hd : 0 < d) (hu : ∀ i j, IsUnit (u i j)) :
    actualZariskiLineSectionProj_generatedMap O u hu ⁻¹ᵁ
        Proj.basicOpen (G O u) (actualZariskiLineSectionRing_gradeInclusion O u d t) =
      (W O u).ι ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O u t := by
  ext x
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp x.property
  let y : chartOpen O u a := ⟨x.val, ha⟩
  have hxy : chartι O u a y = x := Subtype.ext (X.homOfLE_apply (chart_le O u a) y)
  have hmap := congrArg (fun f : (chartOpen O u a).toScheme ⟶ Proj (G O u) => f y)
    (chart_map O u hu a)
  change actualZariskiLineSectionProj_generatedMap O u hu (chartι O u a y) =
    localMap O u a y at hmap
  rw [hxy] at hmap
  change actualZariskiLineSectionProj_generatedMap O u hu x ∈
      Proj.basicOpen (G O u) (actualZariskiLineSectionRing_gradeInclusion O u d t) ↔
    x.val ∈ actualZariskiLinePowerSections_nonvanishing O u t
  rw [hmap]
  have he := congrArg (fun V : (chartOpen O u a).toScheme.Opens => y ∈ V)
    (actualZariskiLineSectionProj_chartMap_preimage O u a.1.2.val t a.2 a.1.2.property hd)
  change (localMap O u a y ∈
      Proj.basicOpen (G O u) (actualZariskiLineSectionRing_gradeInclusion O u d t)) =
    (x.val ∈ actualZariskiLinePowerSections_chartOpen O u t a.2) at he
  rw [he]
  refine ⟨fun h => (le_iSup (actualZariskiLinePowerSections_chartOpen O u t) a.2) h, ?_⟩
  intro hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  let J := (⊤ : X.Opens) ⊓ (O a.2 ⊓ O j)
  have hxi : x.val ∈ (⊤ : X.Opens) ⊓ O a.2 := X.basicOpen_le (a.1.2.val.val a.2) ha
  have hxj : x.val ∈ (⊤ : X.Opens) ⊓ O j := X.basicOpen_le (t.val j) hj
  have hxJ : x.val ∈ J := ⟨hxi.1, hxi.2, hxj.2⟩
  have hOverlap := actualZariskiLinePowerSections_chartOpen_overlap O u t a.2 j (hu a.2 j)
  exact (show x.val ∈ J ⊓ actualZariskiLinePowerSections_chartOpen O u t a.2 from
    hOverlap.symm ▸ ⟨hxJ, hj⟩).2

/-- The map is over the original affine ring of global functions, with
the literal open immersion on the source. -/
theorem actualZariskiLineSectionProj_generatedMap_over (hu : ∀ i j, IsUnit (u i j)) :
    actualZariskiLineSectionProj_generatedMap O u hu ≫ gradedProjToCoefficients (G O u) =
      (W O u).ι ≫ X.toSpecΓ := by
  apply (openCover O u).hom_ext
  intro a
  change chartι O u a ≫
      (actualZariskiLineSectionProj_generatedMap O u hu ≫ gradedProjToCoefficients (G O u)) =
    chartι O u a ≫ (W O u).ι ≫ X.toSpecΓ
  rw [← Category.assoc, chart_map, Scheme.homOfLE_ι_assoc]
  exact actualZariskiLineSectionProj_chartMap_over O u a.1.2.val a.2 a.1.2.property

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

/-- Use the same section algebra grading over the original affine base. -/
def actualAffineSectionProj_generatedMap (hu : ∀ i j, IsUnit (u i j)) :
    (W O u).toScheme ⟶ Proj (actualAffineSectionRing_grade p O u) :=
  actualZariskiLineSectionProj_generatedMap O u hu ≫
    (actualAffineSectionRing_groundProjIso p O u).inv

/-- The canonical comparison on the generated open retains the original affine projection. -/
theorem actualAffineSectionProj_generatedMap_over (hu : ∀ i j, IsUnit (u i j)) :
    actualAffineSectionProj_generatedMap O u p hu ≫
        gradedProjToCoefficients (actualAffineSectionRing_grade p O u) = (W O u).ι ≫ p := by
  let E := actualAffineSectionRing_groundProjIso p O u
  have hE : E.inv ≫ gradedProjToCoefficients (actualAffineSectionRing_grade p O u) =
      gradedProjToCoefficients (G O u) ≫ Spec.map (affineGroundConstantsTop p) := by
    have h := actualAffineSectionRing_groundProjIso_toBase p O u
    change E.hom ≫ _ = _ at h
    rw [← h, Iso.inv_hom_id_assoc]
  unfold actualAffineSectionProj_generatedMap
  rw [Category.assoc, hE, ← Category.assoc, actualZariskiLineSectionProj_generatedMap_over,
    Category.assoc]
  congr 1
  unfold affineGroundConstantsTop
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end WP.AlgebraicGeometry
