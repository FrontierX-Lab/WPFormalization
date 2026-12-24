import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFibreSectionLiftTransport

/-! The nonvanishing loci of powers of the original trivialized line over a field of constants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} {M : X.Modules} {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (f : Y ⟶ X)

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev unitOpen (_ : Unit) : Y.Opens := ⊤
private abbrev unitFrame (i : Unit) : (SheafOfModules.unit Y.ringCatSheaf).over (unitOpen i) ≅
    SheafOfModules.unit (Y.ringCatSheaf.over (unitOpen i)) := Iso.refl _
private abbrev unitTransition (i j : Unit) : Γ(Y, unitOpen i ⊓ unitOpen j) :=
  ↑(actualOpenFrameTransition (unitOpen (Y := Y)) (unitFrame (Y := Y)) i j)

set_option maxHeartbeats 900000 in
-- Evaluate the single original unit frame on its genuine ring of global sections.
private theorem unit_open_top_or_bot (hConst : ∀ a : Γ(Y, ⊤), a = 0 ∨ IsUnit a)
    {d : ℕ} (s : actualZariskiLinePowerSections (unitOpen (Y := Y)) unitTransition d) :
    actualZariskiLinePowerSections_nonvanishing (unitOpen (Y := Y)) unitTransition s = ⊤ ∨
      actualZariskiLinePowerSections_nonvanishing (unitOpen (Y := Y)) unitTransition s = ⊥ := by
  let W : Y.Opens := (⊤ : Y.Opens) ⊓ ⊤
  let b : Γ(Y, W) := s.val ()
  have hW : W = ⊤ := inf_top_eq _
  have hB : ∀ a : Γ(Y, W), a = 0 ∨ IsUnit a := by
    rw [hW]
    exact hConst
  have hOpen : actualZariskiLinePowerSections_nonvanishing unitOpen unitTransition s =
      Y.basicOpen b := by
    simp only [actualZariskiLinePowerSections_nonvanishing, iSup_unique,
      actualZariskiLinePowerSections_chartOpen, b]
  rcases hB b with h | h
  · exact Or.inr (hOpen.trans (by rw [h, Scheme.basicOpen_zero]))
  · exact Or.inl (hOpen.trans ((Y.basicOpen_of_isUnit h).trans hW))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3600000 in
-- Use the exact pullback and reframing of the same homogeneous section.
/-- A power of a section of an actual line has full or empty nonvanishing
on the original test scheme when that pullback line is trivial and its global ring is a field. -/
theorem actualTrivialPullbackLinePower_nonvanishing_top_or_bot
    (hO : iSup O = ⊤) (e : (Scheme.Modules.pullback f).obj M ≅ SheafOfModules.unit Y.ringCatSheaf)
    (hConst : ∀ a : Γ(Y, ⊤), a = 0 ∨ IsUnit a)
    {d : ℕ} (s : actualZariskiLinePowerSections O (u O F) d) :
    f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O (u O F) s = ⊤ ∨
      f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O (u O F) s = ⊥ := by
  let V : ι → Y.Opens := fun i => f ⁻¹ᵁ O i
  let I := (Scheme.Modules.pullback f).obj M
  let G : ∀ i, I.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)) :=
    actualRankOneFrame_pullback O F f (Iso.refl I) hO
  have hV : iSup V = ⊤ := f.iSup_preimage_eq_top hO
  have hU : iSup (unitOpen (Y := Y)) = ⊤ := iSup_const
  let p := actualZariskiLinePowerSections_pullback O (u O F) f d s
  have hp := actualZariskiLinePowerSections_nonvanishing_pullback O (u O F) f s
  have hCoeffs := actualRankOneFrame_pullback_transition O F f (Iso.refl I) hO
  obtain ⟨p', hp'⟩ :=
    actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq V hCoeffs.symm p
  let t := actualRankOnePowerSections_isoOfSheafIso V G unitOpen unitFrame e hV hU d p'
  have ht := actualRankOnePowerSections_isoOfSheafIso_nonvanishing V G unitOpen unitFrame e hV hU p'
  have hOpen : actualZariskiLinePowerSections_nonvanishing (unitOpen (Y := Y)) unitTransition t =
      f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O (u O F) s := ht.trans (hp'.trans hp)
  rw [← hOpen]
  exact unit_open_top_or_bot hConst t

end WP.AlgebraicGeometry.MarkedCurves
