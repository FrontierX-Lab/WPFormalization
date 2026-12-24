import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineNonvanishing

/-! Positive sections pull back the actual homogeneous basic opens to
the nonvanishing opens in their own original line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualZariskiLineSectionRing O u
local notation "G" => actualZariskiLineSectionRing_grade O u
local notation "Grade" => actualZariskiLinePowerSections O u

private abbrev center (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev coeff {d : ℕ} (s : Grade d) : A :=
  actualZariskiLineSectionRing_gradeInclusion O u d s
private theorem coeff_mem {d : ℕ} (s : Grade d) : coeff O u s ∈ G d := ⟨s,rfl⟩
private abbrev U {d : ℕ} (s : Grade d) (i : ι) := actualZariskiLinePowerSections_chartOpen O u s i

/-- In every true original frame, the chart morphism pulls each positive
standard open back to the nonvanishing locus of the corresponding section. -/
theorem actualZariskiLineSectionProj_chartMap_preimage {d e : ℕ}
    (s : Grade d) (t : Grade e) (i : ι) (hd : 0 < d) (he : 0 < e) :
    actualZariskiLineSectionProj_chartMap O u s i hd ⁻¹ᵁ Proj.basicOpen G (coeff O u t) =
      (U O u s i).ι ⁻¹ᵁ U O u t i := by
  let W := U O u s i
  let V := U O u t i
  let eval := actualZariskiLineSectionRing_chartOpenEval O u s i
  let read := actualZariskiLineSectionProj_chartEval O u s i
  let h : W ≤ center O i := X.basicOpen_le _
  let res := (X.presheaf.map (homOfLE h).op).hom
  have hc {k : ℕ} (a : Grade k) : eval (coeff O u a) = res (a.val i) := by
    change res (actualZariskiLineSectionRing_chart O u i (DirectSum.of Grade k a)) = _
    rw [actualZariskiLineSectionRing_chart_of]
  have hunit : IsUnit (eval (coeff O u s)) := by
    rw [hc]
    exact X.toRingedSpace.isUnit_res_basicOpen (s.val i)
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hunit
  have huv : IsUnit v := isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm, hv]⟩
  let frac := Away.isLocalizationElem (coeff_mem O u s) (coeff_mem O u t)
  change (W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom read) ≫
    Proj.awayι G (coeff O u s) (coeff_mem O u s) hd) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen G (coeff_mem O u s) hd (coeff_mem O u t) he,
    SpecMap_preimage_basicOpen, Scheme.Opens.toSpecΓ_preimage_basicOpen]
  change W.ι ⁻¹ᵁ X.basicOpen (read frac) = W.ι ⁻¹ᵁ V
  have heval : read frac = (res (t.val i)) ^ d * v ^ e := by
    dsimp only [read, frac, Away.isLocalizationElem]
    rw [actualZariskiLineSectionProj_chartEval_mk O u s i _ _ _ v hv, map_pow, hc]
  rw [heval, X.basicOpen_mul, X.basicOpen_pow _ hd, X.basicOpen_of_isUnit (huv.pow e)]
  change W.ι ⁻¹ᵁ (X.basicOpen (X.presheaf.map (homOfLE h).op (t.val i)) ⊓ W) = _
  rw [X.basicOpen_res, inf_right_comm, inf_idem]
  ext z
  exact and_iff_right (show (z : W).val ∈ W from (z : W).property)

/-- The actual global section comparison pulls a positive standard open
back to the full nonvanishing locus of its original section. -/
theorem actualZariskiLineSectionProj_comparison_preimage {d : ℕ} (t : Grade d) (hd : 0 < d)
    (hu : ∀ i j, IsUnit (u i j)) (hcover : actualZariskiLineSectionProj_hasPositiveCover O u) :
    actualZariskiLineSectionProj_comparison O u hu hcover ⁻¹ᵁ Proj.basicOpen G (coeff O u t) =
      actualZariskiLinePowerSections_nonvanishing O u t := by
  ext x
  obtain ⟨e,he,s,i,hi⟩ := hcover x
  let y : U O u s i := ⟨x,hi⟩
  have hmap : actualZariskiLineSectionProj_comparison O u hu hcover x =
      actualZariskiLineSectionProj_chartMap O u s i he y :=
    congrArg (fun f : (U O u s i).toScheme ⟶ Proj G => f y)
      (actualZariskiLineSectionProj_comparison_chart O u hu hcover s i he)
  change actualZariskiLineSectionProj_comparison O u hu hcover x ∈
    Proj.basicOpen G (coeff O u t) ↔ x ∈ actualZariskiLinePowerSections_nonvanishing O u t
  rw [hmap]
  have hy := congrArg (fun V : (U O u s i).toScheme.Opens => y ∈ V)
    (actualZariskiLineSectionProj_chartMap_preimage O u s t i he hd)
  change (actualZariskiLineSectionProj_chartMap O u s i he y ∈ Proj.basicOpen G (coeff O u t)) =
    (x ∈ U O u t i) at hy
  rw [hy]
  change x ∈ U O u t i ↔ x ∈ ⨆ j, U O u t j
  refine ⟨fun h => (le_iSup (U O u t) i) h, ?_⟩
  intro hx
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
  let J := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
  have hxi : x ∈ center O i := X.basicOpen_le (f := s.val i) hi
  have hxj : x ∈ center O j := X.basicOpen_le (f := t.val j) hj
  have hxJ : x ∈ J := ⟨hxi.1, hxi.2, hxj.2⟩
  have heq : J ⊓ U O u t i = J ⊓ U O u t j :=
    actualZariskiLinePowerSections_chartOpen_overlap O u t i j (hu i j)
  exact (show x ∈ J ⊓ U O u t i from heq.symm ▸ ⟨hxJ,hj⟩).2

/-- The locus of a pulled-back powered section is the literal inverse
image of the original nonvanishing open. -/
theorem actualZariskiLinePowerSections_nonvanishing_pullback {Y : Scheme.{0}} (f : Y ⟶ X)
    {d : ℕ} (s : Grade d) :
    actualZariskiLinePowerSections_nonvanishing (fun i => f ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u f)
      (actualZariskiLinePowerSections_pullback O u f d s) =
      f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O u s := by
  unfold actualZariskiLinePowerSections_nonvanishing
  rw [f.preimage_iSup]
  apply congrArg iSup
  funext i
  change Y.basicOpen (f.app ((⊤ : X.Opens) ⊓ O i) (s.val i)) =
    f ⁻¹ᵁ X.basicOpen (s.val i)
  exact (Scheme.preimage_basicOpen f (s.val i)).symm

/-- Affine inverse image preserves coverage by the true affine nonvanishing
opens of positive sections. The changed sections are the literal pullbacks. -/
theorem actualZariskiLinePowerSections_affineNonvanishingCover_pullback
    {Y : Scheme.{0}} (f : Y ⟶ X) [IsAffineHom f]
    (h : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : Grade d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing O u s) (y : Y) :
    ∃ (d : ℕ) (_ : 0 < d) (s : Grade d),
      let W := actualZariskiLinePowerSections_nonvanishing (fun i => f ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O u f)
        (actualZariskiLinePowerSections_pullback O u f d s)
      IsAffineOpen W ∧ y ∈ W := by
  obtain ⟨d,hd,s,ha,hy⟩ := h (f y)
  refine ⟨d,hd,s,?_⟩
  dsimp only
  rw [actualZariskiLinePowerSections_nonvanishing_pullback O u f s]
  exact ⟨ha.preimage f, hy⟩

end WP.AlgebraicGeometry
