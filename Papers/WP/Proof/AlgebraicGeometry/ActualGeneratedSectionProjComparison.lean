import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedOpen

/-! The generated-domain and whole-source comparisons use the same actual chart maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev Chart := (Σ d : ℕ, {_s : actualZariskiLinePowerSections O u d // 0 < d}) × ι
private abbrev D (a : Chart O u) :=
  actualZariskiLinePowerSections_chartOpen O u (d := a.1.1) a.1.2.val a.2
private abbrev W := actualZariskiLineSectionProj_generatedOpen O u

/-- The actual positive sections cover precisely when their generated open is the whole source. -/
theorem actualZariskiLineSectionProj_positiveCover_iff_generatedOpen_eq_top :
    actualZariskiLineSectionProj_hasPositiveCover O u ↔ W O u = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x _
    obtain ⟨d, hd, s, i, hx⟩ := h x
    exact Opens.mem_iSup.mpr ⟨(⟨d, ⟨s, hd⟩⟩, i), hx⟩
  · intro h x
    have hx : x ∈ W O u := by rw [h]; exact Set.mem_univ x
    obtain ⟨⟨⟨d, ⟨s, hd⟩⟩, i⟩, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨d, hd, s, i, hi⟩

/-- The original morphism on its section-generated domain is the restriction of
the original whole-source comparison when the positive sections cover. -/
theorem actualZariskiLineSectionProj_generatedMap_eq_ι_comp_comparison
    (hu : ∀ i j, IsUnit (u i j)) (h : actualZariskiLineSectionProj_hasPositiveCover O u) :
    actualZariskiLineSectionProj_generatedMap O u hu =
      (W O u).ι ≫ actualZariskiLineSectionProj_comparison O u hu h := by
  let cover : (W O u).toScheme.OpenCover :=
    Scheme.Cover.mkOfCovers (Chart O u) (fun a => (D O u a).toScheme)
      (fun a => X.homOfLE (le_iSup (D O u) a))
      (by
        intro x
        obtain ⟨a, ha⟩ := Opens.mem_iSup.mp x.property
        refine ⟨a, ⟨⟨x.val, ha⟩, Subtype.ext ?_⟩⟩
        exact X.homOfLE_apply (le_iSup (D O u) a) ⟨x.val, ha⟩)
      (fun _ => inferInstance)
  apply cover.hom_ext
  intro a
  let j : Chart O u := a
  let hle : D O u j ≤ W O u := le_iSup (D O u) j
  have hι : X.homOfLE hle ≫ (W O u).ι = (D O u j).ι := X.homOfLE_ι hle
  change X.homOfLE hle ≫ actualZariskiLineSectionProj_generatedMap O u hu =
    X.homOfLE hle ≫ (W O u).ι ≫
      actualZariskiLineSectionProj_comparison O u hu h
  rw [← Category.assoc (X.homOfLE hle), hι]
  exact (actualZariskiLineSectionProj_generatedMap_chart O u j.1.2.val j.2 j.1.2.property hu).trans
    (actualZariskiLineSectionProj_comparison_chart O u hu h j.1.2.val j.2 j.1.2.property).symm

end WP.AlgebraicGeometry
