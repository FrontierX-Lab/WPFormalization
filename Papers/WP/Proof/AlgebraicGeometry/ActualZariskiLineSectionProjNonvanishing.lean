import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjChart
import Mathlib.AlgebraicGeometry.Gluing

/-! The morphism from the entire original nonvanishing open of a
positive homogeneous section to the projective spectrum of its section ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ}
  (s : actualZariskiLinePowerSections O u d)

private abbrev U (i : ι) := actualZariskiLinePowerSections_chartOpen O u (d := d) s i

/-- The original open on which the chosen section is nowhere zero. -/
def actualZariskiLinePowerSections_nonvanishing : X.Opens := ⨆ i, U O u s i

private abbrev W := actualZariskiLinePowerSections_nonvanishing O u (d := d) s

private theorem chart_le (i : ι) : U O u s i ≤ W O u s := le_iSup (U O u s) i

private def chartCover : (W O u s).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers ι (fun i => (U O u s i).toScheme)
    (fun i => X.homOfLE (chart_le O u (d := d) s i))
    (by
      intro y
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp y.property
      refine ⟨i, ⟨⟨y.val, hi⟩, ?_⟩⟩
      apply (W O u s).ι.isEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      rfl)
    (fun _ => inferInstance)

private theorem chartCover_pullback (i j : ι) :
    IsPullback
      (X.homOfLE (inf_le_left : U O u s i ⊓ U O u s j ≤ U O u s i))
      (X.homOfLE (inf_le_right : U O u s i ⊓ U O u s j ≤ U O u s j))
      ((chartCover O u (d := d) s).f i) ((chartCover O u (d := d) s).f j) := by
  let h := isPullback_opens_inf (U O u s i) (U O u s j)
  have hi : (chartCover O u (d := d) s).f i ≫ (W O u s).ι = (U O u s i).ι :=
    Scheme.homOfLE_ι _ (chart_le O u (d := d) s i)
  have hj : (chartCover O u (d := d) s).f j ≫ (W O u s).ι = (U O u s j).ι :=
    Scheme.homOfLE_ι _ (chart_le O u (d := d) s j)
  let l := PullbackCone.isLimitOfFactors _ _ (W O u s).ι _ _ hi hj h.cone h.isLimit
  exact ⟨⟨(cancel_mono (W O u s).ι).mp (by simpa only [Category.assoc, hi, hj] using h.w)⟩,
    ⟨l⟩⟩

private theorem chartCover_compatible (hd : 0 < d) (i j : ι) :
    let C := chartCover O u (d := d) s
    pullback.fst (C.f i) (C.f j) ≫ actualZariskiLineSectionProj_chartMap O u (d := d) s i hd =
      pullback.snd (C.f i) (C.f j) ≫ actualZariskiLineSectionProj_chartMap O u (d := d) s j hd := by
  dsimp only
  let h := chartCover_pullback O u (d := d) s i j
  apply (cancel_epi h.isoPullback.hom).mp
  rw [← Category.assoc, ← Category.assoc h.isoPullback.hom,
    h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  exact actualZariskiLineSectionProj_chartMap_overlap O u (d := d) s i j hd inf_le_left inf_le_right

/-- The literal chart evaluations glue on the whole original open
where this positive homogeneous section is invertible. -/
def actualZariskiLineSectionProj_nonvanishingMap (hd : 0 < d) :
    (W O u s).toScheme ⟶ Proj (actualZariskiLineSectionRing_grade O u) :=
  (chartCover O u (d := d) s).glueMorphisms
    (fun i => actualZariskiLineSectionProj_chartMap O u (d := d) s i hd)
    (chartCover_compatible O u (d := d) s hd)

/-- Restriction of the glued morphism reads the actual original
coefficients of homogeneous fractions in that chart. -/
theorem actualZariskiLineSectionProj_nonvanishingMap_chart (hd : 0 < d) (i : ι) :
    X.homOfLE (chart_le O u (d := d) s i) ≫
      actualZariskiLineSectionProj_nonvanishingMap O u (d := d) s hd =
    actualZariskiLineSectionProj_chartMap O u (d := d) s i hd :=
  (chartCover O u (d := d) s).ι_glueMorphisms _ _ i

/-- The resulting morphism respects the original structure morphism on
the whole nonvanishing open. -/
theorem actualZariskiLineSectionProj_nonvanishingMap_over (hd : 0 < d) :
    actualZariskiLineSectionProj_nonvanishingMap O u (d := d) s hd ≫
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade O u) =
    (W O u s).ι ≫ X.toSpecΓ := by
  apply (chartCover O u (d := d) s).hom_ext
  intro i
  change X.homOfLE (chart_le O u (d := d) s i) ≫ _ = X.homOfLE (chart_le O u (d := d) s i) ≫ _
  rw [← Category.assoc, actualZariskiLineSectionProj_nonvanishingMap_chart, ← Category.assoc,
    Scheme.homOfLE_ι]
  exact actualZariskiLineSectionProj_chartMap_over O u (d := d) s i hd

/-- Maps from the genuine nonvanishing open are determined on its
original trivializing open cover. -/
theorem actualZariskiLineSectionProj_nonvanishing_hom_ext {Y : Scheme.{0}}
    (f g : (W O u s).toScheme ⟶ Y)
    (h : ∀ i, X.homOfLE (chart_le O u (d := d) s i) ≫ f =
      X.homOfLE (chart_le O u (d := d) s i) ≫ g) : f = g :=
  (chartCover O u (d := d) s).hom_ext f g h

end WP.AlgebraicGeometry
