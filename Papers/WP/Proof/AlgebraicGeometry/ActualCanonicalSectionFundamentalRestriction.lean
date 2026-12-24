import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFiniteDualChartComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalLineExtension

/-! The fundamental differential considered as a genuine canonical
section commutes with actual affine source restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A S T : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing T]
  [Algebra R A] [Algebra R S] [Algebra R T] [Algebra A S] [Algebra A T] [Algebra S T]
  [IsScalarTower R A S] [IsScalarTower R A T] [IsScalarTower R S T] [IsScalarTower A S T]
  [Algebra.Etale A S] [Algebra.Etale A T] [Algebra.Etale S T]

set_option maxHeartbeats 1250000 in
-- Match the normalized original frame through the actual two-step scalar change.
/-- A derivative's literal coefficient in the normalized affine
canonical frame restricts by the original coefficient algebra map. -/
theorem extensionFundamental_frameCoeff_algebraMap (L : ActualRelativeAffineCanonicalLine R A)
    (F : A ≃ₗ[A] L.coefficientModule) (a : S) :
    (extensionFrame (T := T) F).symm
        (L.extensionFundamental (T := T) (D R T (algebraMap S T a))) =
      algebraMap S T ((extensionFrame (T := S) F).symm
        (L.extensionFundamental (T := S) (D R S a))) := by
  let E := AlgebraTensorModule.cancelBaseChange A S T T L.coefficientModule
  let FS := extensionFrame (T := S) F
  let FT := extensionFrame (T := T) F
  let b := FS.symm (L.extensionFundamental (T := S) (D R S a))
  have he := DFunLike.congr_fun L.extensionFundamental_cancelBaseChange ((1 : T) ⊗ₜ[S] D R S a)
  change E (1 ⊗ₜ[S] L.extensionFundamental (T := S) (D R S a)) =
    L.extensionFundamental (T := T)
      (tensorKaehlerEquivOfFormallyEtale R S T ((1 : T) ⊗ₜ[S] D R S a)) at he
  have hD : tensorKaehlerEquivOfFormallyEtale R S T ((1 : T) ⊗ₜ[S] D R S a) =
      D R T (algebraMap S T a) := by
    apply (tensorKaehlerEquivOfFormallyEtale R S T).symm.injective
    rw [LinearEquiv.symm_apply_apply, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  rw [hD] at he
  have hB : FS b = L.extensionFundamental (T := S) (D R S a) :=
    FS.apply_symm_apply _
  change FT.symm (L.extensionFundamental (T := T) (D R T (algebraMap S T a))) = algebraMap S T b
  apply FT.injective
  rw [LinearEquiv.apply_symm_apply, ← he, ← hB]
  change E ((1 : T) ⊗ₜ[S] (b ⊗ₜ[A] F 1)) = (algebraMap S T b) ⊗ₜ[A] F 1
  rw [AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one]

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ projectiveLine K} [X.IsSeparated]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)

private abbrev q := f ≫ lineStructureMorphism K
private abbrev groundOn {W : X.Opens} (hW : IsAffineOpen W) :=
  actualAffineMapAlgebra (hW.fromSpec ≫ q (f := f))

variable {W V : X.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen V) (k : V ≤ W)
  {j : X} (h : W ≤ (F j).originalOpen)

private abbrev subRing := actualAffineMapAlgebra (actualAffineSubopenMap hW hV k)
private abbrev frameRingW := actualAffineMapAlgebra ((F j).fromAffineOpen hW h)
private abbrev frameRingV := actualAffineMapAlgebra ((F j).fromAffineOpen hV (k.trans h))

omit [X.IsSeparated] in
private theorem literalSubRing :
    letI := subRing hW hV k
    algebraMap Γ(X, W) Γ(X, V) = (X.presheaf.map (homOfLE k).op).hom := by
  let := subRing hW hV k
  change (Spec.preimage (actualAffineSubopenMap hW hV k)).hom = _
  rw [ActualRelativeCanonicalModuleFrame.actualAffineSubopenMap_eq_Spec_map hW hV k,
    Spec.preimage_map]

set_option maxHeartbeats 1200000 in
-- Read the refined canonical section in the extended original frame.
/-- The actual canonical section of a derivative has the extended
fundamental coefficient in the original local frame. -/
theorem actualCanonicalAtlasSection_fundamental_coefficient (a : Γ(X, W)) :
    letI := groundOn (f := f) hW
    letI := (F j).ground
    letI := frameRingW F hW h
    letI := (F j).overlapGroundTower hW h
    letI := (F j).overlapEtale hW h
    actualCanonicalModuleAtlasLine_sectionFrame F h
      (actualCanonicalModuleAtlasLine_sectionsFundamental F hW h (D K Γ(X, W) a)) =
        (ActualRelativeAffineCanonicalLine.extensionFrame (T := Γ(X, W)) (F j).frame).symm
          ((F j).line.extensionFundamental (T := Γ(X, W)) (D K Γ(X, W) a)) := by
  let := groundOn (f := f) hW
  let := (F j).ground
  let := frameRingW F hW h
  let := (F j).overlapGroundTower hW h
  let := (F j).overlapEtale hW h
  let L := (F j).line
  let A := L.affineRestrictionIso (T := Γ(X, W))
  let B := actualCanonicalModuleAtlasLine_sectionFrame F h
  let G := ActualRelativeAffineCanonicalLine.extensionFrame (T := Γ(X, W)) (F j).frame
  let da := D K Γ(X, W) a
  change B (B.symm (G.symm (A.val.symm ((F j).overlapCanonicalLine hW h |>.fundamental da)))) = _
  rw [LinearEquiv.apply_symm_apply]
  change G.symm (A.val.symm (((F j).overlapCanonicalLine hW h).fundamental da)) =
    G.symm (L.extensionFundamental (T := Γ(X, W)) da)
  apply congrArg G.symm
  apply A.val.injective
  rw [LinearEquiv.apply_symm_apply]
  let e := tensorKaehlerEquivOfFormallyEtale K (F j).ring Γ(X, W)
  have hA := DFunLike.congr_fun A.property (e.symm da)
  change A.val (L.extensionFundamental (T := Γ(X, W)) da) =
    ((F j).overlapCanonicalLine hW h).fundamental (e (e.symm da)) at hA
  rw [LinearEquiv.apply_symm_apply] at hA
  exact hA.symm

set_option maxRecDepth 3600 in
set_option maxHeartbeats 1550000 in
-- Follow the exact original section restriction and its scalar tower.
/-- The actual fundamental canonical sections of derivatives commute
with the original structure and module restriction maps. -/
theorem actualCanonicalAtlasSection_fundamental_restrict (a : Γ(X, W)) :
    letI := groundOn (f := f) hW
    letI := groundOn (f := f) hV
    openModuleRestriction (actualCanonicalModuleAtlasLine F) k
      (actualCanonicalModuleAtlasLine_sectionsFundamental F hW h (D K Γ(X, W) a)) =
        actualCanonicalModuleAtlasLine_sectionsFundamental F hV (k.trans h)
          (D K Γ(X, V) ((X.presheaf.map (homOfLE k).op) a)) := by
  let := groundOn (f := f) hW
  let := groundOn (f := f) hV
  let := subRing hW hV k
  let := (F j).ground
  let := frameRingW F hW h
  let := frameRingV F hV k h
  let := (F j).overlapGroundTower hW h
  let := (F j).overlapGroundTower hV (k.trans h)
  let := (F j).overlapEtale hW h
  let := (F j).overlapEtale hV (k.trans h)
  let := actualAffineMapAlgebra_etale (actualAffineSubopenMap hW hV k)
  have hT := actualAffineMapAlgebra_compTower ((F j).fromAffineOpen hW h)
    (actualAffineSubopenMap hW hV k)
  rw [(F j).fromAffineOpen_subopen hW hV k h] at hT
  let : IsScalarTower (F j).ring Γ(X, W) Γ(X, V) := hT
  have hG := actualAffineMapAlgebra_groundTower (p := q (f := f)) hW.fromSpec
    (actualAffineSubopenMap hW hV k)
  rw [actualAffineSubopenMap_comp] at hG
  let : IsScalarTower K Γ(X, W) Γ(X, V) := hG
  apply (actualCanonicalModuleAtlasLine_sectionFrame F (k.trans h)).injective
  change actualCanonicalModuleAtlasLine_sectionFrame F (k.trans h)
      ((actualCanonicalModuleAtlasLine F).val.presheaf.map (homOfLE k).op _) = _
  rw [actualCanonicalModuleAtlasLine_sectionFrame_restrict F h k,
    actualCanonicalAtlasSection_fundamental_coefficient F hW h,
    actualCanonicalAtlasSection_fundamental_coefficient F hV (k.trans h)]
  have hρ (x : Γ(X, W)) :
      algebraMap Γ(X, W) Γ(X, V) x = (X.presheaf.map (homOfLE k).op) x :=
    DFunLike.congr_fun (literalSubRing hW hV k) x
  simpa only [hρ] using
    ((F j).line.extensionFundamental_frameCoeff_algebraMap
      (T := Γ(X, V)) (F j).frame a).symm

end WP.AlgebraicGeometry.MarkedCurves
