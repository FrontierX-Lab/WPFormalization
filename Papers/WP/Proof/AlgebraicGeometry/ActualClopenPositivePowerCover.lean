import Papers.WP.Proof.AlgebraicGeometry.ActualClopenLinePowerSectionExtension
import Mathlib.AlgebraicGeometry.Limits

/-! Actual line-power covers on the clopen pieces give the same kind of
cover on their original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {J ι : Type} {Y : J → Scheme.{0}}
  (f : ∀ j, Y j ⟶ X) [∀ j, IsOpenImmersion (f j)]
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev NV {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
    (u : ∀ i j, Γ(X, O i ⊓ O j)) {d : ℕ} :=
  actualZariskiLinePowerSections_nonvanishing O u (d := d)

/-- A genuine coproduct injection has closed image in the same
disjoint union. -/
theorem actualSchemeCoproduct_isClosed_range_injection (j : J) :
    IsClosed (Set.range (Sigma.ι Y j)) := by
  have hCover := (sigmaOpenCover Y).iSup_opensRange
  have hEq : (Set.range (Sigma.ι Y j))ᶜ =
      ⋃ k : {k : J // k ≠ j}, ((Sigma.ι Y k).opensRange : Set (∐ Y : Scheme)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hCover.symm ▸ Opens.mem_top x)
      have hne : k ≠ j := fun h => hx (h ▸ hk)
      exact Set.mem_iUnion.mpr ⟨⟨k, hne⟩, hk⟩
    · intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      intro hx
      exact (Set.disjoint_left.mp (Opens.coe_disjoint.mpr
        (disjoint_opensRange_sigmaι Y k.val j k.property))) hk hx
  apply isOpen_compl_iff.mp
  rw [hEq]
  exact isOpen_iUnion (fun k => (Sigma.ι Y k).opensRange.isOpen)

/-- Actual affine positive nonvanishing sections on clopen
components extend to a cover by genuine affine positive nonvanishing
opens of the original scheme. -/
theorem actualClopenPositivePowerCover_of_components (hc : ∀ j, IsClosed (Set.range (f j)))
    (hTop : (⨆ j, (f j).opensRange) = ⊤)
    (hLocal : ∀ j (x : Y j), ∃ (d : ℕ) (_ : 0 < d)
      (s : actualZariskiLinePowerSections (fun i => f j ⁻¹ᵁ O i)
        (actualZariskiGluedLine_restrictTransition O u (f j)) d),
      x ∈ NV (fun i => f j ⁻¹ᵁ O i) _ s ∧ IsAffineOpen (NV (fun i => f j ⁻¹ᵁ O i) _ s)) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
      x ∈ NV O u s ∧ IsAffineOpen (NV O u s) := by
  intro x
  obtain ⟨j, y, rfl⟩ := Opens.mem_iSup.mp (hTop.symm ▸ Opens.mem_top x)
  obtain ⟨d, hd, s, hy, ha⟩ := hLocal j y
  obtain ⟨t, ht, h₀⟩ := actualClopenLinePowerSection_exists_extension (f j) (hc j) O u s
  refine ⟨d, hd, t, ?_⟩
  dsimp only [NV]
  rw [actualClopenLinePowerSection_extension_nonvanishing (f j) (hc j) O u s t ht h₀]
  exact ⟨⟨y, hy, rfl⟩, ha.image_of_isOpenImmersion (f j)⟩

open scoped Function in
/-- Affineness on the actual finite disjoint components gives an
affine original nonvanishing open. -/
theorem actualClopenPositivePowerCover_nonvanishing_isAffine [Finite J]
    (hTop : (⨆ j, (f j).opensRange) = ⊤)
    (hDisj : Pairwise (Disjoint on fun j => (f j).opensRange))
    {d : ℕ} (s : actualZariskiLinePowerSections O u d)
    (hLocal : ∀ j, IsAffineOpen (NV (fun i => f j ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u (f j))
      (actualZariskiLinePowerSections_pullback O u (f j) d s))) :
    IsAffineOpen (NV O u s) := by
  let V := NV O u s
  let U (j : J) := f j ''ᵁ (f j ⁻¹ᵁ V)
  have hU (j : J) : U j = (f j).opensRange ⊓ V :=
    (f j).image_preimage_eq_opensRange_inf V
  have hAff (j : J) : IsAffineOpen (U j) := by
    have h := hLocal j
    dsimp only [NV] at h
    rw [actualZariskiLinePowerSections_nonvanishing_pullback] at h
    exact h.image_of_isOpenImmersion (f j)
  have hUtop : V = ⨆ j, U j := by
    simp only [hU, ← iSup_inf_eq, hTop, top_inf_eq]
  rw [show NV O u s = V from rfl, hUtop]
  apply IsAffineOpen.iSup_of_disjoint hAff
  intro i j h
  change Disjoint (U i) (U j)
  rw [hU, hU]
  exact (hDisj h).mono inf_le_left inf_le_left

end WP.AlgebraicGeometry.MarkedCurves
