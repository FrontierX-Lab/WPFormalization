import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedKernel

/-! The actual comparison on a positive nonvanishing open is the restriction of the
original generated comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    {n : ℕ} (s : actualZariskiLinePowerSections O u n) (hn : 0 < n)

include hn in
/-- A positive nonvanishing open lies in the actual generated source of the section Proj map. -/
theorem actualSectionProj_nonvanishing_le_generatedOpen :
    actualZariskiLinePowerSections_nonvanishing O u s ≤
      actualZariskiLineSectionProj_generatedOpen O u :=
  iSup_le fun i => le_iSup (fun j :
    (Σ d : ℕ, {_s : actualZariskiLinePowerSections O u d // 0 < d}) × ι =>
      actualZariskiLinePowerSections_chartOpen O u j.1.2.val j.2) (⟨⟨n, ⟨s, hn⟩⟩, i⟩)

/-- On the actual positive source open the two comparison morphisms agree. -/
theorem actualSectionProj_generatedMap_nonvanishing (hu : ∀ i j, IsUnit (u i j)) :
    X.homOfLE (actualSectionProj_nonvanishing_le_generatedOpen O u s hn) ≫
      actualZariskiLineSectionProj_generatedMap O u hu =
    actualZariskiLineSectionProj_nonvanishingMap O u s hn := by
  apply actualZariskiLineSectionProj_nonvanishing_hom_ext O u s
  intro i
  let V := actualZariskiLinePowerSections_nonvanishing O u s
  let W := actualZariskiLineSectionProj_generatedOpen O u
  let Vᵢ := actualZariskiLinePowerSections_chartOpen O u s i
  let h : V ≤ W := actualSectionProj_nonvanishing_le_generatedOpen O u s hn
  let hᵢ : Vᵢ ≤ V := le_iSup (actualZariskiLinePowerSections_chartOpen O u s) i
  have hComp : X.homOfLE hᵢ ≫ X.homOfLE h = X.homOfLE (hᵢ.trans h) := by
    apply (cancel_mono W.ι).mp
    have hV : X.homOfLE h ≫ W.ι = V.ι := X.homOfLE_ι h
    have hVᵢ : X.homOfLE hᵢ ≫ V.ι = Vᵢ.ι := X.homOfLE_ι hᵢ
    have hWᵢ : X.homOfLE (hᵢ.trans h) ≫ W.ι = Vᵢ.ι := X.homOfLE_ι (hᵢ.trans h)
    rw [Category.assoc, hV, hVᵢ, hWᵢ]
  rw [actualZariskiLineSectionProj_nonvanishingMap_chart, ← Category.assoc, hComp]
  exact actualZariskiLineSectionProj_generatedMap_chart O u s i hn hu

end WP.AlgebraicGeometry
