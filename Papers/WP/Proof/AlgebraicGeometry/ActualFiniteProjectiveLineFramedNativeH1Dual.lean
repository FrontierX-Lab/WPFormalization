import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedResidueDual

/-! The finite Laurent residue annihilator computes the dual of the original
native first cohomology on the actual finite flat source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)

private abbrev O (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev U (i : Bool) := f ⁻¹ᵁ O K i
private abbrev W (K : Type) [Field K] := (lineOverlap K).opensRange
private abbrev V := f ⁻¹ᵁ W K
private abbrev q := f ≫ lineStructureMorphism K
private abbrev G (M : X.Modules) := (affineGroundModuleSheafFunctor (q f)).obj M
private abbrev C (M : X.Modules) (i : Bool) := Γ(M, U f i)
private abbrev D (M : X.Modules) := Γ(M, V f)
private abbrev chartK (M : X.Modules) (i : Bool) : Module K (C f M i) :=
  Module.compHom _ ((actualLineChartCoefficient f i).comp Polynomial.C)
private abbrev overlapK (M : X.Modules) : Module K (D f M) :=
  Module.compHom _ ((actualLineOverlapCoefficient f).comp LaurentPolynomial.C)

private theorem compareOverlap : U f false ⊓ U f true = V f := by
  rw [← f.preimage_inf, ← lineOverlap_range]

set_option maxHeartbeats 650000 in
-- The comparison uses the actual ground morphism followed by the original Laurent open.
private theorem overlapGround (k : K) :
    affineGroundConstants (q f) (V f) k =
      actualLineOverlapCoefficient f (LaurentPolynomial.C k) := by
  let l := lineOverlap K
  let e := affineImageSectionsIso l
  let π := lineStructureMorphism K
  have hl : l ≫ π =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K)) := by
    unfold l lineOverlap
    rw [Category.assoc, linePolynomialChart_ground K false, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact WP.Geometry.RelativeP1.originalOverlap_C K false
  have ht : (l ≫ π).appLE ⊤ ⊤ (by simp) = (l ≫ π).appTop := by
    change (l ≫ π).appTop ≫ (Spec (CommRingCat.of (LaurentPolynomial K))).presheaf.map
        (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of (LaurentPolynomial K))).presheaf.map_id (op ⊤), Category.comp_id]
  have he : affineGroundConstants π (W K) ≫ e.hom =
      CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K) := by
    dsimp only [e, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, Scheme.Hom.appLE_comp_appLE, ht, hl,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hf : affineGroundConstants π (W K) ≫ f.app (W K) = affineGroundConstants (q f) (V f) := by
    unfold affineGroundConstants
    rw [Category.assoc, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have h : affineGroundConstants π (W K) k = e.inv (LaurentPolynomial.C k) := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    have hz := ConcreteCategory.congr_hom he k
    change e.hom (affineGroundConstants π (W K) k) = LaurentPolynomial.C k at hz
    rw [hz, Iso.inv_hom_id_apply]
  change affineGroundConstants (q f) (V f) k = f.app (W K) (e.inv (LaurentPolynomial.C k))
  rw [← h, ← ConcreteCategory.comp_apply, hf]

private def overlapCechEquiv (M : X.Modules) :
    letI := overlapK f M
    (G f M).obj.obj (op (U f false ⊓ U f true)) ≃ₗ[K] D f M := by
  let : Module K (D f M) := overlapK f M
  let e : (G f M).obj.obj (op (V f)) ≃ₗ[K] D f M := by
    refine { AddEquiv.refl _ with map_smul' := ?_ }
    intro k x
    change k • x = actualLineOverlapCoefficient f (LaurentPolynomial.C k) •
      (show D f M from x)
    rw [affineGroundModuleSheafFunctor_smul, overlapGround]
  exact ((G f M).obj.mapIso (eqToIso (compareOverlap f).symm).op).toLinearEquiv.trans e

private abbrev B (i : Fin 2) := U f (decide (i = 1))

private theorem twoCover : iSup (B f) = ⊤ := by
  have h : iSup (U f) = ⊤ := f.iSup_preimage_eq_top (lineTwoChartCover K).iSup_opensRange
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (h.symm ▸ Opens.mem_top x)
  cases i
  · exact Opens.mem_iSup.mpr ⟨0, hi⟩
  · exact Opens.mem_iSup.mpr ⟨1, hi⟩

set_option maxHeartbeats 1300000 in
-- The restrictions commute after transporting only the actual affine overlap equality.
/-- The coefficient-scaled difference quotient is literally the native first
cohomology of the same source sheaf over its original ground field. -/
def actualFiniteProjectiveLine_framedModuleGroundDifferenceEquivNativeH1
    [IsFinite f] (M : X.Modules) [M.IsQuasicoherent] :
    letI := chartK f M false
    letI := chartK f M true
    letI := overlapK f M
    (D f M ⧸ (actualFiniteProjectiveLine_framedModuleGroundDifference f M).range) ≃ₗ[K]
      actualNativeAffineModuleCohomology (q f) M 1 := by
  let : Module K (C f M false) := chartK f M false
  let : Module K (C f M true) := chartK f M true
  let : Module K (D f M) := overlapK f M
  let e := overlapCechEquiv f M
  let δ := actualTwoOpenDifference (G f M) (U f)
  let μ := actualFiniteProjectiveLine_framedModuleGroundDifference f M
  have hδ (a : (G f M).obj.obj (op (U f false)))
      (b : (G f M).obj.obj (op (U f true))) : e (δ (a, b)) = μ (a, b) := by
    let h (i : Bool) : V f ≤ U f i := by
      rw [← compareOverlap f]
      cases i
      · exact inf_le_left
      · exact inf_le_right
    have hr (i : Bool) (hle : U f false ⊓ U f true ≤ U f i)
        (s : (G f M).obj.obj (op (U f i))) :
        (G f M).obj.map (eqToHom (compareOverlap f).symm).op
          ((G f M).obj.map (homOfLE hle).op s) = (G f M).obj.map (homOfLE (h i)).op s := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    change (G f M).obj.map (eqToHom (compareOverlap f).symm).op
      ((G f M).obj.map (homOfLE inf_le_right).op b -
        (G f M).obj.map (homOfLE inf_le_left).op a) =
      -((G f M).obj.map (homOfLE (h false)).op a) + ((G f M).obj.map (homOfLE (h true)).op b)
    rw [map_sub, hr true inf_le_right b, hr false inf_le_left a, sub_eq_neg_add]
  have h : δ.range.map e.toLinearMap = μ.range := by
    ext z
    constructor
    · rintro ⟨_, ⟨⟨a,b⟩, rfl⟩, rfl⟩
      exact ⟨(a,b), (hδ a b).symm⟩
    · rintro ⟨⟨a,b⟩, rfl⟩
      exact ⟨δ (a,b), ⟨(a,b),rfl⟩, hδ a b⟩
  let E := Submodule.Quotient.equiv δ.range μ.range e h
  exact E.symm.trans ((actualTwoOpenCechQuotientEquivH1 (G f M) (U f)).trans
    (actualAffineModuleCechH1LinearEquivNative (q f) M (B f)
      (fun i => (isAffineOpen_opensRange (linePolynomialChart K (decide (i = 1)))).preimage f)
      (twoCover f)))

/-- Finite Laurent residue coefficients represent the actual ground dual of
native H¹ on the original finite flat source. -/
theorem actualFiniteFlatProjectiveLine_framedModule_nativeH1ResidueDual
    [IsFinite f] [Flat f] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (A : ι → X.Opens)
    (F : ∀ i, M.over (A i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (A i)))
    (hA : iSup A = ⊤) :
    ∃ (n : ℕ) (g : (Fin n →₀ LaurentPolynomial K) ≃ₗ[LaurentPolynomial K]
        (Fin n →₀ LaurentPolynomial K)),
      Nonempty (actualLaurentCechResidueAnnihilator (actualFreeLaurentTransitionInCoefficients g)
        ≃ₗ[K] (actualNativeAffineModuleCohomology (q f) M 1 →ₗ[K] K)) := by
  let : Module K (C f M false) := chartK f M false
  let : Module K (C f M true) := chartK f M true
  let : Module K (D f M) := overlapK f M
  obtain ⟨n, g, ⟨E⟩⟩ := actualFiniteFlatProjectiveLine_framedModule_differenceResidueDual f M A F hA
  let e := actualFiniteProjectiveLine_framedModuleGroundDifferenceEquivNativeH1 f M
  exact ⟨n, g, ⟨E.trans (LinearEquiv.arrowCongr e (LinearEquiv.refl K K))⟩⟩

end WP.AlgebraicGeometry.ProjectiveH1
