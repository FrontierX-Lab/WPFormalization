import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAlignedNaturality

/-! Positive sections of the original curve provide charts on which
the actual comparison to the section Proj can be tested. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

variable {Y Z : Scheme.{0}} {κ : Type}
  (P : κ → Y.Opens) (v : ∀ i j, Γ(Y, P i ⊓ P j))
  {A : ℕ → Type} (T : ∀ d, A d → actualZariskiLinePowerSections P v d)

private abbrev E (d : ℕ) (t : actualZariskiLinePowerSections P v d) (j : κ) :=
  actualZariskiLinePowerSections_chartOpen P v t j

/-- Equality of scheme maps can be checked on the original nonvanishing
opens of any chosen collection of actual positive sections covering the source. -/
theorem actualZariskiLineSectionProj_hom_ext_of_pulledCover
    (hC : ∀ y : Y, ∃ (d : ℕ) (_ : 0 < d) (s : A d) (j : κ), y ∈ E P v d (T d s) j)
    {a b : Y ⟶ Z}
    (h : ∀ (d : ℕ) (_ : 0 < d) (s : A d) (j : κ),
      (E P v d (T d s) j).ι ≫ a = (E P v d (T d s) j).ι ≫ b) : a = b := by
  let I := (Σ d : ℕ, {_s : A d // 0 < d}) × κ
  let U (k : I) := E P v k.1.1 (T k.1.1 k.1.2.val) k.2
  let C : Y.OpenCover := Scheme.Cover.mkOfCovers I (fun k => (U k).toScheme)
    (fun k => (U k).ι) (by
      intro y
      obtain ⟨d, hd, s, j, hy⟩ := hC y
      exact ⟨(⟨d, ⟨s, hd⟩⟩, j), ⟨⟨y, hy⟩, rfl⟩⟩)
    (fun _ => inferInstance)
  apply C.hom_ext
  intro k
  exact h k.1.1 k.1.2.property k.1.2.val k.2

end WP.AlgebraicGeometry
