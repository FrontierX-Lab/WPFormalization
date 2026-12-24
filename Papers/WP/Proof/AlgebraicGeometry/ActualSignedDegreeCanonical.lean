import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeCanonicalCohomology

/-! The sum of the signed orders of a rational canonical section is twice the genus minus two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

open WP.Geometry WP.Geometry.ModuleHomSheaf WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

variable [X.IsSeparated] {g : ℕ} {q : X ⟶ Spec (CommRingCat.of K)}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)

set_option maxHeartbeats 1200000 in
-- The structure and canonical Čech comparisons are applied on exactly the same cover.
theorem canonical_degree [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsReduced X]
    (P : PrestableFieldFibre q g) (E : Identification (Functions q) (Forms A) V)
    (h : iSup U = ⊤) (ha : ∀ i, IsAffineOpen (U i))
    (hU : ∀ i j, i ≠ j → U i ⊓ U j ≤ V) (d : Fin m → ℤ)
    (L : ∀ i, E.Presentation (U i) (d i)) :
    ∑ i, d i = 2 * (g : ℤ) - 2 := by
  let _ := P.finiteH1
  let c := functionsTop q P
  let j := (actualFiniteOrderedCechHomologyOneEquivOpenCover (Functions q) U).symm.trans
    (actualFiniteOrderedCechHomologyOneEquivNativeStructure q U h ha)
  let _ : Module.Finite K (Sec (Functions q) ⊤) :=
    Module.Finite.of_surjective c.toLinearMap c.surjective
  let _ : Module.Finite K (OpenCoverLinearCechH1 (Functions q) U) :=
    Module.Finite.of_surjective j.symm.toLinearMap j.symm.surjective
  obtain ⟨e⟩ := exists_actualPrestableCanonicalGlobalSectionsEquivNativeH1Dual q P A
  let _ : Module.Finite K (Sec (Forms A) ⊤) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let _ := actualCanonicalModuleAtlasLine_locallyFree A
  obtain ⟨hf, hr⟩ := forms_h1 q P A
  let u := actualAffineModuleCechH1LinearEquivNative q (actualCanonicalModuleAtlasLine A) U ha h
  let _ : Module.Finite K (OpenCoverLinearCechH1 (Forms A) U) :=
    Module.Finite.of_surjective u.symm.toLinearMap u.symm.surjective
  have h₀ : finrank K (Sec (Forms A) ⊤) = g := actualPrestableCanonicalGlobalSections_finrank q P A
  have h₁ : finrank K (OpenCoverLinearCechH1 (Forms A) U) = 1 := u.finrank_eq.trans hr
  have hj : finrank K (OpenCoverLinearCechH1 (Functions q) U) = g := j.finrank_eq.trans P.genus
  rw [E.sum h hU d L, h₀, h₁, ← c.finrank_eq, Module.finrank_self, hj]
  omega

/-- A canonical frame on an original curve gives a linear trivialization
on every smaller open, with restriction compatible with that of functions. -/
def frame (i : X) : Identification (Forms A) (Functions q) (A i).originalOpen where
  equiv {W} h := by
    let T := actualCanonicalModuleAtlasLine_sectionFrame A h
    refine { __ := T.toAddEquiv, map_smul' := ?_ }
    intro a x
    change T (a • (show Sec (Forms A) W from x)) = a • (show Sec (Functions q) W from T x)
    rw [affineGroundModuleSheafFunctor_smul, T.map_smul, function_smul]
    rfl
  restrict h l x := (actualCanonicalModuleAtlasLine_sectionFrame_restrict A h l x).symm

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
