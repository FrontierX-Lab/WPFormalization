import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkOriginalGoodFibreComponents
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineNormalizedComponentCover

/-! The other original normalized components have positive covers in the
original canonical frames inherited from the one-marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev FC := cartesianStableFamily F y
private abbrev X := F.prestable.curve
private abbrev C := (FC F y).prestable.curve
private abbrev q := (FC F y).prestable.projection
private abbrev s := (FC F y).prestable.marks
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F
private abbrev f := pullback.fst F.prestable.projection y
private abbrev T := F.prestable.geometricFibres K y

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev V (i : Fin m) := f F y ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u F O A) (f F y)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev N (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))
private abbrev ν (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k)) ≫
    actualReducedCurveComponentι (e k)

set_option maxRecDepth 4900 in
set_option maxHeartbeats 7400000 in
-- The original smooth mark cannot lie on a second component, so its normalized twist is
-- empty there.
/-- The original canonical line is positively generated on each other
normalized component, using only the original marked stability and the
identification of the component carrying that mark. -/
theorem actualForgetOnlyMarkGeometricCanonical_goodComponent_hasAffinePositiveCover
    (hO : iSup O = ⊤) (hRange : 2 < 2 * g + 1)
    (hMark : ∃ p : Spec (CommRingCat.of K) ⟶ N F y e j, p ≫ ν F y e j = s F y 0)
    (hSmooth : SmoothAt (q F y) (s F y 0 (IsLocalRing.closedPoint K))) :
    letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
    letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
    letI : IsProper (q F y) := (T F y).proper
    let W (k : Fin (n + 1)) (i : Fin m) :=
      actualNormalizationComponentι (q F y) e k ⁻¹ᵁ
        (actualGenericStalkCoproductMap (C F y)).fromNormalization ⁻¹ᵁ V F y O i
    let w (k : Fin (n + 1)) := actualZariskiGluedLine_restrictTransition
      (fun i => (actualGenericStalkCoproductMap (C F y)).fromNormalization ⁻¹ᵁ V F y O i)
      (actualZariskiGluedLine_restrictTransition (V F y O) (v F y O A)
        (actualGenericStalkCoproductMap (C F y)).fromNormalization)
      (actualNormalizationComponentι (q F y) e k)
    ∀ (k) (_ : k ≠ j) (x : N F y e k),
      ∃ (d : ℕ) (_ : 0 < d) (u : actualZariskiLinePowerSections (W k) (w k) d),
        x ∈ actualZariskiLinePowerSections_nonvanishing (W k) (w k) u ∧
          IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (W k) (w k) u) := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (T F y).proper
  dsimp only
  intro k hk x
  obtain ⟨p, u, hu, huz⟩ := actualForgetOnlyMarkGeometricCanonical_goodComponent_hasRationalZero
    F y e j hRange hMark hSmooth k hk
  let U := V F y O
  let w₀ := v F y O A
  let LC := (Scheme.Modules.pullback (f F y)).obj (L F)
  let AC := actualRankOneFrame_pullback O A (f F y) (Iso.refl LC) hO
  have hFrame : (fun i k => (actualOpenFrameTransition U AC i k).val) = w₀ :=
    actualRankOneFrame_pullback_transition O A (f F y) (Iso.refl LC) hO
  have hV : iSup U = ⊤ := (f F y).iSup_preimage_eq_top hO
  have hLocal := actualFramedLine_normalizedComponent_affinePositiveCover_of_rationalZero
    (q F y) (T F y).nodal e k LC U AC hV p u hu huz x
  let b := (actualGenericStalkCoproductMap (C F y)).fromNormalization
  let a := actualNormalizationComponentι (q F y) e k
  let W (i : Fin m) := a ⁻¹ᵁ b ⁻¹ᵁ U i
  let H (r : ∀ i j : Fin m, Γ(C F y, U i ⊓ U j)) : Prop :=
    let v := actualZariskiGluedLine_restrictTransition (fun i => b ⁻¹ᵁ U i)
      (actualZariskiGluedLine_restrictTransition U r b) a
    ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections W v d),
      x ∈ actualZariskiLinePowerSections_nonvanishing W v s ∧
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing W v s)
  change H (fun i j => (actualOpenFrameTransition U AC i j).val) at hLocal
  change H w₀
  exact Eq.mp (congrArg H hFrame) hLocal

end WP.AlgebraicGeometry.MarkedCurves
