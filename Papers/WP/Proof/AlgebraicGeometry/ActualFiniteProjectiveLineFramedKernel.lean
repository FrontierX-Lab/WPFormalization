import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedLocalizedBases

/-! The actual finite projective model gives a finite section kernel
on the original projective-line chart cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial LaurentPolynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev O (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W (K : Type) [Field K] := (lineOverlap K).opensRange
private abbrev M₀ (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :=
  Γ(M, f ⁻¹ᵁ O K i)
private abbrev M₁ (f : X ⟶ projectiveLine K) (M : X.Modules) := Γ(M, f ⁻¹ᵁ W K)

private abbrev chartK (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    Module K (M₀ f M i) :=
  Module.compHom _ ((actualLineChartCoefficient f i).comp Polynomial.C)

private abbrev overlapK (f : X ⟶ projectiveLine K) (M : X.Modules) :
    Module K (M₁ f M) :=
  Module.compHom _ ((actualLineOverlapCoefficient f).comp LaurentPolynomial.C)

/-- The literal kernel of the actual two restrictions for the original
projective-line chart cover. -/
def actualFiniteProjectiveLine_framedModuleGroundSectionKernel
    (f : X ⟶ projectiveLine K) (M : X.Modules) : ModuleCat K :=
  letI := chartK f M false
  letI := chartK f M true
  letI := overlapK f M
  ModuleCat.of K ((actualFiniteProjectiveLine_framedModuleGroundDifference f M).ker : Type)

/-- Degree-zero descent data on the two actual affine charts of the
finite flat map are finite over the ground field. -/
theorem actualFiniteFlatProjectiveLine_framedModuleGroundSectionKernel_finite
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f]
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (U : ι → X.Opens)
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (hU : iSup U = ⊤) :
    Module.Finite K (actualFiniteProjectiveLine_framedModuleGroundSectionKernel f M) := by
  let : Module K (M₀ f M false) := chartK f M false
  let : Module K (M₀ f M true) := chartK f M true
  let : Module K (M₁ f M) := overlapK f M
  let μ := actualFiniteProjectiveLine_framedModuleGroundDifference f M
  obtain ⟨T, P, Q, d, a, b, hP, -, _, -, hd⟩ :=
    actualFiniteFlatProjectiveLine_framedModule_finiteProjectiveDifference f M U F hU
  let : Module.Finite K P := hP
  change Module.Finite K μ.ker
  let pr : μ.ker →ₗ[K] P :=
    (LinearMap.snd K T P).comp (a.toLinearMap.comp μ.ker.subtype)
  apply Module.Finite.of_injective pr
  intro x y h
  apply Subtype.ext
  apply a.injective
  have h₀ (z : μ.ker) : (a z.val).1 = 0 := by
    have hz := hd z.val
    change b (μ z.val) = (LinearMap.id.prodMap d) (a z.val) at hz
    rw [show μ z.val = 0 from z.property, map_zero] at hz
    exact (congrArg Prod.fst hz).symm
  exact Prod.ext ((h₀ x).trans (h₀ y).symm) h

private abbrev G (f : X ⟶ projectiveLine K) (M : X.Modules) :=
  (affineGroundModuleSheafFunctor (f ≫ lineStructureMorphism K)).obj M

set_option maxHeartbeats 900000 in
-- Compare the scheme chart's ground action before passing to its polynomial coordinates.
private theorem chartConstants (f : X ⟶ projectiveLine K) (i : Bool) (a : K) :
    affineGroundConstants (f ≫ lineStructureMorphism K) (f ⁻¹ᵁ O K i) a =
      actualLineChartCoefficient f i (Polynomial.C a) := by
  let j := linePolynomialChart K i
  let e := affineImageSectionsIso j
  let π := lineStructureMorphism K
  have ht : (j ≫ π).appLE ⊤ ⊤ (by simp) = (j ≫ π).appTop := by
    change (j ≫ π).appTop ≫ (Spec (CommRingCat.of (Polynomial K))).presheaf.map (𝟙 (op ⊤)) = _
    rw [(Spec (CommRingCat.of (Polynomial K))).presheaf.map_id (op ⊤), Category.comp_id]
  have he : affineGroundConstants π (O K i) ≫ e.hom =
      CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K) := by
    dsimp only [e, affineImageSectionsIso, Iso.trans_hom, Iso.symm_hom]
    rw [imageSections_inv, affineGroundConstants, Category.assoc,
      ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom,
      Scheme.Hom.appLE_comp_appLE, ht, linePolynomialChart_ground K i,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  have ha : affineGroundConstants π (O K i) a = e.inv (Polynomial.C a) := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    have hz := ConcreteCategory.congr_hom he a
    change e.hom (affineGroundConstants π (O K i) a) = Polynomial.C a at hz
    rw [hz, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  have hf : affineGroundConstants π (O K i) ≫ f.app (O K i) =
      affineGroundConstants (f ≫ π) (f ⁻¹ᵁ O K i) := by
    unfold affineGroundConstants
    rw [Category.assoc, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  change affineGroundConstants (f ≫ π) (f ⁻¹ᵁ O K i) a = f.app (O K i) (e.inv (Polynomial.C a))
  rw [← ha, ← ConcreteCategory.comp_apply, hf]

private def chartGroundEquiv (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    letI := chartK f M i
    (G f M).obj.obj (op (f ⁻¹ᵁ O K i)) ≃ₗ[K] M₀ f M i := by
  let : Module K (M₀ f M i) := chartK f M i
  refine { AddEquiv.refl _ with map_smul' := ?_ }
  intro a x
  change a • x = actualLineChartCoefficient f i (Polynomial.C a) • (show M₀ f M i from x)
  rw [affineGroundModuleSheafFunctor_smul, chartConstants]

set_option maxHeartbeats 1700000 in
-- The exact section maps are composed in the actual underlying module sheaf.
/-- Global sections of the genuine source line on a finite flat map to
the original projective line are finite over its actual field. -/
theorem actualFiniteFlatProjectiveLine_framedModule_globalSections_finite
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f]
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (U : ι → X.Opens)
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (hU : iSup U = ⊤) :
    Module.Finite K ((G f M).obj.obj (op ⊤)) := by
  let (i : Bool) : Module K (M₀ f M i) := chartK f M i
  let : Module K (M₁ f M) := overlapK f M
  let V (i : Bool) := f ⁻¹ᵁ O K i
  have hV : iSup V = ⊤ := f.iSup_preimage_eq_top (lineTwoChartCover K).iSup_opensRange
  let res (i : Bool) : (G f M).obj.obj (op ⊤) →ₗ[K] M₀ f M i :=
    (chartGroundEquiv f M i).toLinearMap.comp
      ((G f M).obj.map (homOfLE (show V i ≤ ⊤ from le_top)).op).hom
  let μ := actualFiniteProjectiveLine_framedModuleGroundDifference f M
  have hμ (s : (G f M).obj.obj (op ⊤)) : μ (res false s, res true s) = 0 := by
    have hle (i : Bool) : f ⁻¹ᵁ W K ≤ V i := f.preimage_mono (by
      change (lineOverlap K).opensRange ≤ O K i
      rw [lineOverlap_range]
      cases i
      · exact inf_le_left
      · exact inf_le_right)
    let x : Γ(M, ⊤) := s
    change -(M.presheaf.map (homOfLE (hle false)).op
        (M.presheaf.map (homOfLE (show V false ≤ ⊤ from le_top)).op x)) +
      M.presheaf.map (homOfLE (hle true)).op
        (M.presheaf.map (homOfLE (show V true ≤ ⊤ from le_top)).op x) = 0
    rw [← openModuleRestriction_apply, ← openModuleRestriction_apply,
      ← openModuleRestriction_apply, ← openModuleRestriction_apply,
      ← openModuleRestriction_trans, ← openModuleRestriction_trans]
    exact neg_add_cancel _
  let e := ((res false).prod (res true)).codRestrict μ.ker hμ
  let : Module.Finite K μ.ker :=
    actualFiniteFlatProjectiveLine_framedModuleGroundSectionKernel_finite f M U F hU
  apply Module.Finite.of_injective e
  intro x y h
  have h' := congrArg Subtype.val h
  apply (G f M).eq_of_locally_eq' V ⊤
    (fun i => homOfLE (show V i ≤ ⊤ from le_top)) hV.ge
  intro i
  cases i
  · exact (chartGroundEquiv f M false).injective (congrArg Prod.fst h')
  · exact (chartGroundEquiv f M true).injective (congrArg Prod.snd h')

end WP.AlgebraicGeometry.ProjectiveH1
