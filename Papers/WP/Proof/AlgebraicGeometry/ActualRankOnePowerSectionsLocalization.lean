import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.RingTheory.Flat.Localization

/-! Every actual positive powered section on a principal affine base
open is an original global section after multiplication by a unit there. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry

section ScalarNonvanishing

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

/-- A genuine scalar multiplies the nonvanishing locus by its own
principal open in every actual rank-one frame. -/
theorem actualZariskiLinePowerSections_nonvanishing_smul {d : ℕ}
    (r : Γ(X, ⊤)) (s : actualZariskiLinePowerSections O u d) :
    actualZariskiLinePowerSections_nonvanishing O u (r • s) =
      X.basicOpen r ⊓ actualZariskiLinePowerSections_nonvanishing O u s := by
  unfold actualZariskiLinePowerSections_nonvanishing
  rw [inf_iSup_eq]
  apply congrArg iSup
  funext i
  let W := (⊤ : X.Opens) ⊓ O i
  let a : W ≤ (⊤ : X.Opens) := inf_le_left
  change X.basicOpen (X.presheaf.map (homOfLE a).op r * s.val i) =
    X.basicOpen r ⊓ X.basicOpen (s.val i)
  rw [X.basicOpen_mul, X.basicOpen_res, inf_comm W, inf_assoc,
    inf_eq_right.mpr (X.basicOpen_le (f := s.val i))]

end ScalarNonvanishing

namespace MarkedCurves

private theorem actualPowerSections_ground_smul {S : Type} [CommRing S] {Z : Scheme.{0}}
    (p : Z ⟶ Spec (CommRingCat.of S)) {ι : Type}
    (O : ι → Z.Opens) (u : ∀ i j, Γ(Z, O i ⊓ O j))
    (d : ℕ) (r : S) (a : actualAffinePowerSections p O u d) :
    (show actualZariskiLinePowerSections O u d from r • a) =
      affineGroundConstantsTop p r • (show actualZariskiLinePowerSections O u d from a) := by
  have h : affineGroundConstants p ⊤ = affineGroundConstantsTop p :=
    congrArg ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ ·) p.appLE_eq_app
  rw [← h]
  exact affineGroundModuleSheafFunctor_smul p
    (actualZariskiGluedLine O (fun i j => u i j ^ d)) ⊤ r a

section MultiplicativeLocalization

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
  {X Y : Scheme.{0}} {L : X.Modules} {ι : Type}
  (S : Submonoid R) [IsLocalization S K]
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {f : Y ⟶ X}
  (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  (O : ι → X.Opens) (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  [QuasiCompact q] [IsSeparated q]

private abbrev w (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev Q (i : ι) := f ⁻¹ᵁ O i
private abbrev z := actualZariskiGluedLine_restrictTransition O (w O F) f

include H S

set_option maxHeartbeats 650000 in
-- The flat affine comparison supplies the literal localization of the original power sections.
/-- An actual powered section of the inherited frames over any
multiplicative localization is an original coefficient numerator divided by one element. -/
theorem actualRankOnePowerSections_isLocalization_clearDenominator
    (hO : iSup O = ⊤) (d : ℕ)
    (s : actualAffinePowerSections p (Q (f := f) O) (z (f := f) O F) d) :
    ∃ (t : S) (a : actualAffinePowerSections q O (w O F) d),
      (algebraMap R K (t : R)) • s =
        (show actualAffinePowerSections p (Q (f := f) O) (z (f := f) O F) d from
          actualZariskiLinePowerSections_pullback O (w O F) f d a) := by
  let : Module.Flat R K := IsLocalization.flat K S
  let A := actualAffinePowerSections q O (w O F) d
  let E := actualRankOnePowerFlatSectionEquiv H O F hO d
  let v := E.symm s
  let k := TensorProduct.mk R K A 1
  let : IsLocalizedModule S k := IsLocalization.tensorProduct_isLocalizedModule S K
  obtain ⟨⟨a, t⟩, ha⟩ := IsLocalizedModule.surj S k v
  refine ⟨t, a, ?_⟩
  change (t : R) • v = (1 : K) ⊗ₜ[R] a at ha
  rw [← IsScalarTower.algebraMap_smul K] at ha
  have h := congrArg E ha
  rw [map_smul, E.apply_symm_apply, actualRankOnePowerFlatSectionEquiv_tmul, one_smul] at h
  exact h

/-- Multiplicative localization preserves the actual nonvanishing opens
of powered sections after an original numerator is chosen. -/
theorem actualRankOnePowerSections_isLocalization_nonvanishing_preimage
    (hO : iSup O = ⊤) {d : ℕ}
    (s : actualZariskiLinePowerSections (Q (f := f) O) (z (f := f) O F) d) :
    ∃ a : actualZariskiLinePowerSections O (w O F) d,
      f ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O (w O F) a =
        actualZariskiLinePowerSections_nonvanishing (Q (f := f) O) (z (f := f) O F) s := by
  obtain ⟨t, a, ha⟩ := actualRankOnePowerSections_isLocalization_clearDenominator S H O F hO d
    (show actualAffinePowerSections p (Q (f := f) O) (z (f := f) O F) d from s)
  let b : Γ(Y, ⊤) := affineGroundConstantsTop p (algebraMap R K t)
  have hb : IsUnit b := (IsLocalization.map_units K t).map (affineGroundConstantsTop p).hom
  let a₀ : actualZariskiLinePowerSections O (w O F) d := a
  have h : actualZariskiLinePowerSections_pullback O (w O F) f d a₀ = b • s := by
    change (show actualZariskiLinePowerSections (Q (f := f) O) (z (f := f) O F) d from
      actualZariskiLinePowerSections_pullback O (w O F) f d a) = b • s
    rw [← ha]
    exact actualPowerSections_ground_smul p (Q (f := f) O) (z (f := f) O F) d (algebraMap R K t) s
  refine ⟨a₀, ?_⟩
  rw [← actualZariskiLinePowerSections_nonvanishing_pullback O (w O F) f a₀, h,
    actualZariskiLinePowerSections_nonvanishing_smul, Y.basicOpen_of_isUnit hb, top_inf_eq]

end MultiplicativeLocalization

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} {M : X.Modules} {ι : Type}
  (r : R) {q : X ⟶ Spec (CommRingCat.of R)}
  {p : Y ⟶ Spec (CommRingCat.of (Localization.Away r))} {g : Y ⟶ X}
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))
  (O : ι → X.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  [QuasiCompact q] [IsSeparated q]

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev P (i : ι) := g ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) g

include H

set_option maxHeartbeats 650000 in
-- The actual flat comparison of powered sections is the localization of the original module.
/-- Every section in the actual inherited frames over a principal base
open is the literal pullback of an original section after clearing one denominator. -/
theorem actualRankOnePowerSections_localization_clearDenominator
    (hO : iSup O = ⊤) (d : ℕ)
    (s : actualAffinePowerSections p (P (g := g) O) (v (g := g) O F) d) :
    ∃ (n : ℕ) (a : actualAffinePowerSections q O (u O F) d),
      (algebraMap R (Localization.Away r) (r ^ n)) • s =
        (show actualAffinePowerSections p (P (g := g) O) (v (g := g) O F) d from
          actualZariskiLinePowerSections_pullback O (u O F) g d a) := by
  obtain ⟨⟨_, n, rfl⟩, a, ha⟩ :=
    actualRankOnePowerSections_isLocalization_clearDenominator (Submonoid.powers r) H O F hO d s
  exact ⟨n, a, ha⟩

end MarkedCurves

end WP.AlgebraicGeometry
