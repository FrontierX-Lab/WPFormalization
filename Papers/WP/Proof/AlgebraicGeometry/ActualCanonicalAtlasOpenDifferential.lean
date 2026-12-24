import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasOpenRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSectionFundamentalRestriction

/-! The actual open-immersion comparison of canonical atlases
preserves their genuine affine fundamental differential sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)} {q : Y ⟶ Spec (CommRingCat.of K)}

private abbrev groundOn {Z : Scheme.{0}} (r : Z ⟶ Spec (CommRingCat.of K))
    {V : Z.Opens} (hV : IsAffineOpen V) := actualAffineMapAlgebra (hV.fromSpec ≫ r)

/-- The original derivative as a genuine section in an actual affine
subopen of the canonical frame. -/
def actualCanonicalModuleAtlasLine_affineDerivative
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
theorem actualCanonicalModuleAtlasLine_affineDerivative_coefficient
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {U : X.Opens} {x : X}
    (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen) (a : Γ(X, U)) :
    let := groundOn p hU
    let := (F x).ground
    let := actualAffineMapAlgebra ((F x).fromAffineOpen hU hx)
    let := (F x).overlapGroundTower hU hx
    let := (F x).overlapEtale hU hx
    actualCanonicalModuleAtlasLine_sectionFrame F hx
      (actualCanonicalModuleAtlasLine_affineDerivative F hU hx a) =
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

set_option maxHeartbeats 1450000 in
-- The transition multiplies a frame coefficient, and the affine comparison preserves the derivative.
omit [X.IsSeparated] in
private theorem transition_fundamentalCoefficient
    {x z : X} (F : ActualRelativeCanonicalModuleFrame p x)
    (G : ActualRelativeCanonicalModuleFrame p z) {U : X.Opens}
    (hU : IsAffineOpen U) (hx : U ≤ F.originalOpen) (hz : U ≤ G.originalOpen)
    (a : Γ(X, U)) :
    let := groundOn p hU
    let := F.ground
    let := G.ground
    let := actualAffineMapAlgebra (F.fromAffineOpen hU hx)
    let := actualAffineMapAlgebra (G.fromAffineOpen hU hz)
    let := F.overlapGroundTower hU hx
    let := G.overlapGroundTower hU hz
    let := F.overlapEtale hU hx
    let := G.overlapEtale hU hz
    (F.transition G hU hx hz : Γ(X, U)) *
        (extensionFrame (T := Γ(X, U)) F.frame).symm
          (F.line.extensionFundamental (T := Γ(X, U)) (D K Γ(X, U) a)) =
      (extensionFrame (T := Γ(X, U)) G.frame).symm
        (G.line.extensionFundamental (T := Γ(X, U)) (D K Γ(X, U) a)) := by
  let T := Γ(X, U)
  let := groundOn p hU
  let := F.ground
  let := G.ground
  let := actualAffineMapAlgebra (F.fromAffineOpen hU hx)
  let := actualAffineMapAlgebra (G.fromAffineOpen hU hz)
  let := F.overlapGroundTower hU hx
  let := G.overlapGroundTower hU hz
  let := F.overlapEtale hU hx
  let := G.overlapEtale hU hz
  let e := (F.line.extensionCompare (T := T) G.line).val
  let P := extensionFrame (T := T) F.frame
  let Q := extensionFrame (T := T) G.frame
  let ω := D K T a
  let f := P.symm (F.line.extensionFundamental (T := T) ω)
  let η := Q.symm (e (P 1))
  let g := Q.symm (G.line.extensionFundamental (T := T) ω)
  change η * f = g
  apply Q.injective
  rw [show Q g = G.line.extensionFundamental (T := T) ω from Q.apply_symm_apply _]
  have he := DFunLike.congr_fun (F.line.extensionCompare (T := T) G.line).property ω
  change e (F.line.extensionFundamental (T := T) ω) =
    G.line.extensionFundamental (T := T) ω at he
  rw [← he]
  calc
    _ = f • Q η := by rw [mul_comm, ← smul_eq_mul, map_smul]
    _ = f • e (P 1) := congrArg (f • ·) (Q.apply_symm_apply _)
    _ = e (P f) := by rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    _ = _ := congrArg e (P.apply_symm_apply _)

set_option maxHeartbeats 1100000 in
-- The actual affine frame comparison preserves the common fundamental differential.
/-- The differential section on an actual common affine open is
independent of the chosen original canonical frame. -/
theorem actualCanonicalModuleAtlasLine_affineDerivative_compare
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {U : X.Opens} {x y : X}
    (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen) (hy : U ≤ (F y).originalOpen)
    (a : Γ(X, U)) :
    actualCanonicalModuleAtlasLine_affineDerivative F hU hx a =
      actualCanonicalModuleAtlasLine_affineDerivative F hU hy a := by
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
theorem actualCanonicalModuleAtlasLine_affineDerivative_restrict
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) {U V : X.Opens} {x : X}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hx : U ≤ (F x).originalOpen) (a : Γ(X, U)) :
    (actualCanonicalModuleAtlasLine F).presheaf.map (homOfLE h).op
        (actualCanonicalModuleAtlasLine_affineDerivative F hU hx a) =
      actualCanonicalModuleAtlasLine_affineDerivative F hV (h.trans hx)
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
    actualCanonicalModuleAtlasLine_affineDerivative_coefficient F hU hx,
    actualCanonicalModuleAtlasLine_affineDerivative_coefficient F hV (h.trans hx)]
  have hρ : algebraMap E T = (X.presheaf.map (homOfLE h).op).hom := by
    change (Spec.preimage (actualAffineSubopenMap hU hV h)).hom = _
    rw [ActualRelativeCanonicalModuleFrame.actualAffineSubopenMap_eq_Spec_map hU hV h,
      Spec.preimage_map]
  change (X.presheaf.map (homOfLE h).op).hom _ =
    (extensionFrame (T := T) (F x).frame).symm
      ((F x).line.extensionFundamental (D K T ((X.presheaf.map (homOfLE h).op).hom a)))
  rw [← hρ]
  exact ((F x).line.extensionFundamental_frameCoeff_algebraMap (F x).frame a).symm


variable (j : Y ⟶ X) [IsOpenImmersion j] (hj : j ≫ p = q)
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)

set_option maxRecDepth 2600 in
set_option maxHeartbeats 3700000 in
-- Transport the fundamental frame coefficient through the actual affine open immersion.
/-- In the adjoint of the genuine canonical open comparison, an
original affine differential section restricts to the intrinsic
affine differential section of the pulled coefficient. -/
theorem actualCanonicalModuleAtlasLine_openImmersionIso_adjoint_affineDerivative
    {U : X.Opens} {x : X} {y : Y} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (j ⁻¹ᵁ U)) (hx : U ≤ (F x).originalOpen)
    (hy : U ≤ ((G y).pushOpen j hj).originalOpen) (a : Γ(X, U)) :
    let hyV := (j.preimage_mono hy).trans ((G y).pushOpen_originalOpen j hj).le
    (((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _)
      (actualCanonicalModuleAtlasLine_openImmersionIso j hj F G).hom).val.app (op U)
        (actualCanonicalModuleAtlasLine_affineDerivative F hU hx a) =
      actualCanonicalModuleAtlasLine_affineDerivative G hV hyV (j.app U a) := by
  intro hyV
  apply (actualCanonicalModuleAtlasLine_sectionFrame G hyV).injective
  rw [actualCanonicalModuleAtlasLine_openImmersionIso_adjoint_affineSectionFrame j hj F G hU hx hy,
    actualCanonicalModuleAtlasLine_affineDerivative_coefficient F hU hx,
    transition_fundamentalCoefficient (F x) ((G y).pushOpen j hj) hU hx hy,
    actualCanonicalModuleAtlasLine_affineDerivative_coefficient G hV hyV]
  let B := (G y).ring
  let E := Γ(X, U)
  let T := Γ(Y, j ⁻¹ᵁ U)
  let b := (G y).pushOpen j hj
  let e := Spec.map (j.app U)
  have hRange : U ≤ j.opensRange := by
    refine hy.trans ?_
    change ((G y).toOriginal ≫ j).opensRange ≤ j.opensRange
    rw [Scheme.Hom.opensRange_comp]
    exact j.image_le_opensRange _
  let : IsIso (j.app U) := j.isIso_app U hRange
  let : IsOpenImmersion e := inferInstance
  let := (G y).ground
  let := groundOn p hU
  let := groundOn q hV
  let : Algebra B E := actualAffineMapAlgebra (b.fromAffineOpen hU hy)
  let : Algebra B T := actualAffineMapAlgebra ((G y).fromAffineOpen hV hyV)
  let : Algebra E T := actualAffineMapAlgebra e
  let : IsScalarTower K B E := b.overlapGroundTower hU hy
  let : IsScalarTower K B T := (G y).overlapGroundTower hV hyV
  let : Algebra.Etale B E := b.overlapEtale hU hy
  let : Algebra.Etale B T := (G y).overlapEtale hV hyV
  let : Algebra.Etale E T := actualAffineMapAlgebra_etale e
  have h0 : e ≫ hU.fromSpec = hV.fromSpec ≫ j := by
    have h := hU.SpecMap_appLE_fromSpec j hV le_rfl
    rw [j.appLE_eq_app] at h
    exact h
  have hf : e ≫ b.fromAffineOpen hU hy = (G y).fromAffineOpen hV hyV := by
    apply (cancel_mono ((G y).toOriginal ≫ j)).mp
    change (e ≫ b.fromAffineOpen hU hy) ≫ b.toOriginal =
      (G y).fromAffineOpen hV hyV ≫ (G y).toOriginal ≫ j
    have hB := congrArg (· ≫ j) ((G y).fromAffineOpen_comp hV hyV)
    calc
      _ = e ≫ hU.fromSpec := by rw [Category.assoc, b.fromAffineOpen_comp]
      _ = _ := h0.trans (by simpa only [Category.assoc] using hB.symm)
  let : IsScalarTower B E T := by
    have h := actualAffineMapAlgebra_compTower (b.fromAffineOpen hU hy) e
    rw [hf] at h
    exact h
  let : IsScalarTower K E T := by
    have h : e ≫ hU.fromSpec ≫ p = hV.fromSpec ≫ q := by
      rw [← Category.assoc, h0, Category.assoc, hj]
    have h' := actualAffineMapAlgebra_compTower (hU.fromSpec ≫ p) e
    rw [h] at h'
    exact h'
  have hr : algebraMap E T = (j.app U).hom := by
    change (Spec.preimage (Spec.map (j.app U))).hom = _
    rw [Spec.preimage_map]
  change (j.app U).hom
      ((extensionFrame (T := E) (G y).frame).symm
        ((G y).line.extensionFundamental (T := E) (D K E a))) =
    (extensionFrame (T := T) (G y).frame).symm
      ((G y).line.extensionFundamental (T := T) (D K T ((j.app U).hom a)))
  rw [← hr]
  exact ((G y).line.extensionFundamental_frameCoeff_algebraMap (G y).frame a).symm

end WP.AlgebraicGeometry.MarkedCurves
