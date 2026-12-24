import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameOverlapDifferentialReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameDifferentialIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSectionFundamentalRestriction

/-! The differential sections on actual affine charts over arbitrary rings,
including the full valuation base and its closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [CommRing K] {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)} {q : Y ⟶ Spec (CommRingCat.of K)}

private abbrev groundOn {Z : Scheme.{0}} (r : Z ⟶ Spec (CommRingCat.of K))
    {V : Z.Opens} (hV : IsAffineOpen V) := actualAffineMapAlgebra (hV.fromSpec ≫ r)

/-- The original derivative as a genuine section in an actual affine
subopen of the canonical frame. -/
def actualValuationAtlasDerivative
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {U : X.Opens} {x : X}
    (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen) (a : Γ(X, U)) :
    Γ(actualCanonicalModuleAtlasLine F, U) := by
  let := groundOn p hU
  exact (actualCanonicalModuleAtlasLine_affineSectionEquiv F hU hx).symm
    (((F x).overlapCanonicalLine hU hx).fundamental (D K Γ(X, U) a))

set_option maxHeartbeats 1150000 in
-- Read the actual differential in the given extended frame of the affine module.
/-- The differential section has the literal coefficient of the
extended fundamental map in the original frame. -/
theorem actualValuationAtlasDerivative_coefficient
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {U : X.Opens} {x : X}
    (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen) (a : Γ(X, U)) :
    let := groundOn p hU
    let := (F x).ground
    let := actualAffineMapAlgebra ((F x).fromAffineOpen hU hx)
    let := (F x).overlapGroundTower hU hx
    let := (F x).overlapEtale hU hx
    actualCanonicalModuleAtlasLine_sectionFrame F hx
      (actualValuationAtlasDerivative F hU hx a) =
        (extensionFrame (T := Γ(X, U)) (F x).frame).symm
          ((F x).line.extensionFundamental (T := Γ(X, U)) (D K Γ(X, U) a)) := by
  let := groundOn p hU
  let := (F x).ground
  let := actualAffineMapAlgebra ((F x).fromAffineOpen hU hx)
  let := (F x).overlapGroundTower hU hx
  let := (F x).overlapEtale hU hx
  let L := (F x).line
  let A := L.affineRestrictionIso (T := Γ(X, U))
  let B := actualCanonicalModuleAtlasLine_sectionFrame F hx
  let G := extensionFrame (T := Γ(X, U)) (F x).frame
  let da := D K Γ(X, U) a
  change B (B.symm
      (G.symm (A.val.symm (((F x).overlapCanonicalLine hU hx).fundamental da)))) = _
  rw [LinearEquiv.apply_symm_apply]
  change G.symm (A.val.symm (((F x).overlapCanonicalLine hU hx).fundamental da)) =
    G.symm (L.extensionFundamental (T := Γ(X, U)) da)
  apply congrArg G.symm
  apply A.val.injective
  rw [LinearEquiv.apply_symm_apply]
  let e := tensorKaehlerEquivOfFormallyEtale K (F x).ring Γ(X, U)
  have hA := DFunLike.congr_fun A.property (e.symm da)
  change A.val (L.extensionFundamental (T := Γ(X, U)) da) =
    ((F x).overlapCanonicalLine hU hx).fundamental (e (e.symm da)) at hA
  rw [LinearEquiv.apply_symm_apply] at hA
  exact hA.symm

-- The actual affine frame comparison preserves the common fundamental differential.
/-- The differential section on an actual common affine open is
independent of the chosen original canonical frame. -/
theorem actualValuationAtlasDerivative_compare
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {U : X.Opens} {x y : X}
    (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen) (hy : U ≤ (F y).originalOpen)
    (a : Γ(X, U)) :
    actualValuationAtlasDerivative F hU hx a =
      actualValuationAtlasDerivative F hU hy a := by
  let := groundOn p hU
  let A := actualCanonicalModuleAtlasLine_affineSectionEquiv F hU hx
  let B := actualCanonicalModuleAtlasLine_affineSectionEquiv F hU hy
  let L := (F x).overlapCanonicalLine hU hx
  let M := (F y).overlapCanonicalLine hU hy
  let ω := D K Γ(X, U) a
  apply B.injective
  change B (A.symm (L.fundamental ω)) = B (B.symm (M.fundamental ω))
  rw [← actualCanonicalModuleAtlasLine_affineSectionEquiv_compare F hU hx hy,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (L.compare M).property ω

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2200000 in
-- The actual affine subopen ring and the extended frame preserve the original derivative.
/-- The fundamental section of the original canonical atlas commutes
with restriction to any smaller actual affine subopen of the chart. -/
theorem actualValuationAtlasDerivative_restrict
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {U V : X.Opens} {x : X}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hx : U ≤ (F x).originalOpen) (a : Γ(X, U)) :
    (actualCanonicalModuleAtlasLine F).presheaf.map (homOfLE h).op
        (actualValuationAtlasDerivative F hU hx a) =
      actualValuationAtlasDerivative F hV (h.trans hx)
        ((X.presheaf.map (homOfLE h).op) a) := by
  let s := actualAffineSubopenMap hU hV h
  let E := Γ(X, U)
  let T := Γ(X, V)
  let B := (F x).ring
  let := groundOn p hU
  let := groundOn p hV
  let : Algebra E T := actualAffineMapAlgebra s
  let := (F x).ground
  let : Algebra B E := actualAffineMapAlgebra ((F x).fromAffineOpen hU hx)
  let : Algebra B T := actualAffineMapAlgebra ((F x).fromAffineOpen hV (h.trans hx))
  let : IsScalarTower K B E := (F x).overlapGroundTower hU hx
  let : IsScalarTower K B T := (F x).overlapGroundTower hV (h.trans hx)
  let : Algebra.Etale B E := (F x).overlapEtale hU hx
  let : Algebra.Etale B T := (F x).overlapEtale hV (h.trans hx)
  let : Algebra.Etale E T := actualAffineMapAlgebra_etale s
  let : IsScalarTower B E T := by
    have hh := actualAffineMapAlgebra_compTower ((F x).fromAffineOpen hU hx) s
    rw [(F x).fromAffineOpen_subopen hU hV h hx] at hh
    exact hh
  let : IsScalarTower K E T := by
    have hh := actualAffineMapAlgebra_groundTower (p := p) hU.fromSpec s
    rw [actualAffineSubopenMap_comp] at hh
    exact hh
  apply (actualCanonicalModuleAtlasLine_sectionFrame F (h.trans hx)).injective
  change actualCanonicalModuleAtlasLine_sectionFrame F (h.trans hx)
      ((actualCanonicalModuleAtlasLine F).val.presheaf.map (homOfLE h).op _) = _
  rw [actualCanonicalModuleAtlasLine_sectionFrame_restrict F hx h,
    actualValuationAtlasDerivative_coefficient F hU hx,
    actualValuationAtlasDerivative_coefficient F hV (h.trans hx)]
  have hρ : algebraMap E T = (X.presheaf.map (homOfLE h).op).hom := by
    change (Spec.preimage (actualAffineSubopenMap hU hV h)).hom = _
    rw [ActualRelativeCanonicalModuleFrame.actualAffineSubopenMap_eq_Spec_map hU hV h,
      Spec.preimage_map]
  change (X.presheaf.map (homOfLE h).op).hom _ =
    (extensionFrame (T := T) (F x).frame).symm
      ((F x).line.extensionFundamental (D K T ((X.presheaf.map (homOfLE h).op).hom a)))
  rw [← hρ]
  exact ((F x).line.extensionFundamental_frameCoeff_algebraMap (F x).frame a).symm

/-- On an actual overlap this is the intrinsic derivative in the affine
canonical module, expressed in the frame used for the Gauss comparison. -/
theorem actualValuationAtlasDerivative_readout
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {U : X.Opens} {x : X}
    (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen) (a : Γ(X, U)) :
    let := groundOn p hU
    actualCanonicalModuleAtlasLine_sectionFrame F hx
      (actualValuationAtlasDerivative F hU hx a) =
        actualCanonicalFrameDerivative ((F x).overlapCanonicalLine hU hx)
          ((F x).overlapCanonicalFrame hU hx) a := by
  let := groundOn p hU
  let C := actualCanonicalModuleAtlasLine_sectionFrame F hx
  let E := (F x).overlapCanonicalFrame hU hx
  let L := (F x).overlapCanonicalLine hU hx
  change C (C.symm (E.symm (L.fundamental (D K Γ(X,U) a)))) = _
  exact C.apply_symm_apply _

end WP.AlgebraicGeometry.MarkedCurves
