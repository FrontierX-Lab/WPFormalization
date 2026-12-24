import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerSectionsLocalization

/-! Positive generation of the original line descends at each point from
its true flat scalar extension, with the original power degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TensorProduct
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {f : Y ⟶ X}
  (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  {M : X.Modules} {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev P (i : ι) := f ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) f
private abbrev A (d : ℕ) := actualAffinePowerSections q O (u O F) d
private abbrev B (d : ℕ) := actualAffinePowerSections p (P (f := f) O) (v (f := f) O F) d
private abbrev W {d : ℕ} (a : A (q := q) O F d) :=
  actualZariskiLinePowerSections_nonvanishing O (u O F) a
private abbrev V {d : ℕ} (b : B (p := p) (f := f) O F d) :=
  actualZariskiLinePowerSections_nonvanishing (P (f := f) O) (v (f := f) O F) b

include H

set_option maxHeartbeats 950000 in
-- A flat tensor comparison writes every section as a sum of scalar multiples of original ones.
/-- If a genuine powered section after flat extension is nonvanishing
at a point, an original section of that degree is nonvanishing at its image. -/
theorem actualRankOnePowerSections_exists_nonvanishing_of_flatBaseChange
    [Module.Flat R K] [QuasiCompact q] [IsSeparated q] (hO : iSup O = ⊤)
    {d : ℕ} {y : Y} (b : B (p := p) (f := f) O F d) (hy : y ∈ V (p := p) (f := f) O F b) :
    ∃ a : A (q := q) O F d, f y ∈ W (q := q) O F a := by
  let E := actualRankOnePowerFlatSectionEquiv H O F hO d
  by_contra! h
  have hVanishing (t : K ⊗[R] A (q := q) O F d) : y ∉ V (p := p) (f := f) O F (E t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a s =>
      rw [show E (a ⊗ₜ[R] s) = _ from actualRankOnePowerFlatSectionEquiv_tmul H O F hO d a s]
      let t : B (p := p) (f := f) O F d :=
        actualZariskiLinePowerSections_pullback O (u O F) f d s
      let r := affineGroundConstantsTop p a
      have hScalar : (affineGroundConstants p ⊤) = affineGroundConstantsTop p :=
        congrArg ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ·) p.appLE_eq_app
      have hsmul : (a • t : B (p := p) (f := f) O F d) =
          r • (show actualZariskiLinePowerSections (P (f := f) O) (v (f := f) O F) d from t) := by
        dsimp only [r]
        rw [← hScalar]
        exact affineGroundModuleSheafFunctor_smul p
          (actualZariskiGluedLine (P (f := f) O) (fun i j => v (f := f) O F i j ^ d)) ⊤ a t
      change y ∉ actualZariskiLinePowerSections_nonvanishing (P (f := f) O) (v (f := f) O F)
        (a • t : B (p := p) (f := f) O F d)
      rw [hsmul, actualZariskiLinePowerSections_nonvanishing_smul]
      intro hbad
      have ht : y ∈ f ⁻¹ᵁ W (q := q) O F s := by
        rw [← actualZariskiLinePowerSections_nonvanishing_pullback O (u O F) f s]
        exact hbad.2
      exact h s ht
    | add t t' ht ht' =>
      rw [map_add]
      intro hbad
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hbad
      let a : actualZariskiLinePowerSections (P (f := f) O) (v (f := f) O F) d := E t
      let a' : actualZariskiLinePowerSections (P (f := f) O) (v (f := f) O F) d := E t'
      change y ∈ Y.basicOpen (a.val i + a'.val i) at hi
      rcases (Y.basicOpen_add_le (a.val i) (a'.val i) hi) with h₁ | h₂
      · exact ht (Opens.mem_iSup.mpr ⟨i, h₁⟩)
      · exact ht' (Opens.mem_iSup.mpr ⟨i, h₂⟩)
  exact hVanishing (E.symm b) (by rwa [E.apply_symm_apply])

end WP.AlgebraicGeometry.MarkedCurves
