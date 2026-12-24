import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAffineHomLaurentDual
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalStructureDuality

/-! Actual global Hom sections into the canonical module are the
regular Laurent dual of the original framed source module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.ModuleHomSheaf

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)
  [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)
  (M : X.Modules) [M.IsQuasicoherent]

private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W := (lineOverlap K).opensRange
private abbrev U (i : Bool) := f ⁻¹ᵁ O (K := K) i
private abbrev V := f ⁻¹ᵁ W (K := K)
private abbrev A (i : Bool) := Γ(projectiveLine K, O (K := K) i)
private abbrev C₀ := Γ(projectiveLine K, W (K := K))
private abbrev D := Γ(X, V f)
private abbrev L := LaurentPolynomial K
private abbrev ω := actualCanonicalModuleAtlasLine F
private abbrev α := -(T (-2) : L (K := K))
private abbrev β := -(T 2 : L (K := K))

local instance chartAction (i : Bool) : Module (A (K := K) i) Γ(M, U f i) :=
  Module.compHom _ (f.app (O (K := K) i)).hom
local instance overlapAction : Module (L (K := K)) Γ(M, V f) :=
  Module.compHom _ (actualLineOverlapCoefficient f)

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem overlap_eq : U f false ⊓ U f true = V f := by
  rw [← f.preimage_inf, ← lineOverlap_range]

private abbrev leOverlap (i : Bool) : V f ≤ U f i := by
  rw [← overlap_eq f]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev res (i : Bool) := openModuleRestriction M (leOverlap f i)

private abbrev chartEval (i : Bool) :=
  (affineImageSectionsIso (linePolynomialChart K i)).commRingCatIsoToRingEquiv

private def chartInclusion (i : Bool) : A (K := K) i →+* L (K := K) :=
  (lineLaurentPolynomial K i).comp (chartEval (K := K) i).toRingHom

omit [CharZero K] in
private theorem chartInclusion_injective (i : Bool) :
    Function.Injective (chartInclusion (K := K) i) := by
  have h : Function.Injective (lineLaurentPolynomial K i) := by
    cases i
    · rw [lineLaurent_negative, lineLaurent_positive]
      exact (LaurentPolynomial.invert (R := K)).injective.comp Polynomial.toLaurent_injective
    · rw [lineLaurent_positive]
      exact Polynomial.toLaurent_injective
  exact h.comp (chartEval (K := K) i).injective

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  [M.IsQuasicoherent] in
private theorem module_res_smul (i : Bool) (a : A (K := K) i) (z : Γ(M, U f i)) :
    res f M i (a • z) = chartInclusion (K := K) i a • res f M i z := by
  have h := actualFiniteProjectiveLine_originalModuleRestriction_smul f M i (chartEval i a) z
  change res f M i (f.app (O (K := K) i) (((chartEval (K := K) i).symm)
      ((chartEval (K := K) i) a)) • z) = _ at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h

private def liftChart (i : Bool) (l : Module.Dual (L (K := K)) Γ(M, V f))
    (hl : ∀ z, l (res f M i z) ∈ Set.range (chartInclusion (K := K) i)) :
    Module.Dual (A (K := K) i) Γ(M, U f i) := by
  let p (z : Γ(M, U f i)) := Classical.choose (hl z)
  have hp (z : Γ(M, U f i)) : chartInclusion i (p z) = l (res f M i z) :=
    Classical.choose_spec (hl z)
  refine ⟨⟨p, ?_⟩, ?_⟩
  · intro x y
    apply chartInclusion_injective i
    rw [map_add, hp, hp, hp, map_add, map_add]
  · intro a z
    apply chartInclusion_injective i
    change chartInclusion i (p (a • z)) = chartInclusion i (a * p z)
    rw [hp, map_mul, hp, module_res_smul, map_smul]
    rfl

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  [M.IsQuasicoherent] in
private theorem liftChart_apply (i : Bool) (l : Module.Dual (L (K := K)) Γ(M, V f))
    (hl : ∀ z, l (res f M i z) ∈ Set.range (chartInclusion (K := K) i)) (z : Γ(M, U f i)) :
    chartInclusion i (liftChart f M i l hl z) = l (res f M i z) :=
  Classical.choose_spec (hl z)

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem α_mul_β : (α (K := K)) * β = 1 := by
  rw [neg_mul_neg, ← T_add]
  exact T_zero

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem β_mul_α : (β (K := K)) * α = 1 := by
  rw [mul_comm, α_mul_β]

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  [M.IsQuasicoherent] in
private theorem regular_chart_positive (l : actualFiniteProjectiveLine_residueDual f M)
    (z : Γ(M, U f true)) :
    l.val (res f M true z) ∈ Set.range (chartInclusion (K := K) true) := by
  have hl := (actualFiniteProjectiveLine_residueDual_mem_iff_regular f M l.val).mp l.property
  obtain ⟨a, ha⟩ := (actualLineLaurent_positive_range_iff _).mpr (hl.1 z)
  exact ⟨(chartEval (K := K) true).symm a, by simpa only [chartInclusion, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] using ha⟩

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  [M.IsQuasicoherent] in
private theorem regular_chart_reciprocal (l : actualFiniteProjectiveLine_residueDual f M)
    (z : Γ(M, U f false)) :
    ((β (K := K)) • l.val) (res f M false z) ∈ Set.range (chartInclusion (K := K) false) := by
  have hl := (actualFiniteProjectiveLine_residueDual_mem_iff_regular f M l.val).mp l.property
  obtain ⟨a, ha⟩ := (actualLineLaurent_negative_differential_range_iff _).mpr (hl.2 z)
  refine ⟨(chartEval (K := K) false).symm a, ?_⟩
  change lineLaurentPolynomial K false ((chartEval (K := K) false)
    ((chartEval (K := K) false).symm a)) = (β (K := K)) * l.val (res f M false z)
  rw [RingEquiv.apply_symm_apply, ← ha, ← mul_assoc, β_mul_α, one_mul]

private abbrev hCover := ∀ i (x : X), x ∈ U f i →
  ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i, f x ∈ C.val.openSet

variable (hC : hCover f)

private abbrev H := homSheaf X M (ω f F)
private abbrev G := (affineGroundModuleSheafFunctor (f ≫ lineStructureMorphism K)).obj (H f F M)

private abbrev topRestriction (i : Bool) :=
  restrict X M (ω f F) (le_top : U f i ≤ ⊤)

private abbrev homRestriction (i : Bool) :=
  restrict X M (ω f F) (leOverlap f i)

private abbrev readout (i : Bool) := actualCanonicalOriginalOverlapHomEquiv f F M i (hC i)

private def globalReadout (s : HomSection X M (ω f F) ⊤) : Module.Dual (L (K := K)) Γ(M, V f) :=
  readout f F M hC true (restrict X M (ω f F) (le_top : V f ≤ ⊤) s)

private theorem globalReadout_chart (i : Bool) (s : HomSection X M (ω f F) ⊤) :
    globalReadout f F M hC s =
      (if i then (1 : L (K := K)) else α) •
        readout f F M hC i (homRestriction f F M i (topRestriction f F M i s)) := by
  rw [show homRestriction f F M i (topRestriction f F M i s) =
    restrict X M (ω f F) (le_top : V f ≤ ⊤) s from restrict_comp X M (ω f F) _ _ _]
  cases i
  · exact actualCanonicalOriginalOverlapHomEquiv_coordinateChange f F M (hC false) (hC true) _
  · simp [globalReadout, readout]

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem sourceCharts_cover : iSup (U f) = ⊤ :=
  f.iSup_preimage_eq_top (lineTwoChartCover K).iSup_opensRange

private theorem globalReadout_regular (s : HomSection X M (ω f F) ⊤) :
    globalReadout f F M hC s ∈ actualFiniteProjectiveLine_residueDual f M := by
  rw [actualFiniteProjectiveLine_residueDual_mem_iff_regular]
  constructor
  · intro z n hn
    rw [globalReadout_chart f F M hC true]
    simp only [ite_true, one_smul]
    rw [actualCanonicalOriginalOverlapHomEquiv_restrict]
    apply (actualLineLaurent_positive_range_iff _).mp _ n hn
    exact ⟨_, rfl⟩
  · intro z n hn
    rw [globalReadout_chart f F M hC false]
    change ((α (K := K)) * (readout f F M hC false
      (homRestriction f F M false (topRestriction f F M false s))) (res f M false z)).coeff n = 0
    rw [actualCanonicalOriginalOverlapHomEquiv_restrict]
    apply (actualLineLaurent_negative_differential_range_iff _).mp _ n hn
    exact ⟨_, rfl⟩

private theorem chartPreimage_exists (i : Bool)
    (l : Module.Dual (L (K := K)) Γ(M, V f))
    (hl : ∀ z, l (res f M i z) ∈ Set.range (chartInclusion (K := K) i)) :
    ∃ s : HomSection X M (ω f F) (U f i),
      readout f F M hC i (homRestriction f F M i s) = l := by
  let e := actualCanonicalOriginalChartHomEquiv f F M i (hC i)
  let s := e.symm (liftChart f M i l hl)
  refine ⟨s, actualFiniteProjectiveLine_laurentFunctional_ext_on_originalChart f M i _ _ ?_⟩
  intro z
  rw [actualCanonicalOriginalOverlapHomEquiv_restrict]
  change chartInclusion i (e s z) = _
  rw [show e s = liftChart f M i l hl from e.apply_symm_apply _]
  exact liftChart_apply f M i l hl z

private theorem globalReadout_injective : Function.Injective (globalReadout f F M hC) := by
  intro s t h
  apply (G f F M).eq_of_locally_eq' (U f) ⊤ (fun _ => homOfLE le_top)
    (sourceCharts_cover f).ge s t
  intro i
  change topRestriction f F M i s = topRestriction f F M i t
  let e := actualCanonicalOriginalChartHomEquiv f F M i (hC i)
  apply e.injective
  apply LinearMap.ext
  intro z
  apply chartInclusion_injective i
  have heq (a : HomSection X M (ω f F) ⊤) :
      globalReadout f F M hC a (res f M i z) =
        (if i then (1 : L (K := K)) else α) *
          chartInclusion i (e (topRestriction f F M i a) z) := by
    rw [globalReadout_chart f F M hC i]
    change _ * (readout f F M hC i
      (homRestriction f F M i (topRestriction f F M i a))) (res f M i z) = _
    rw [actualCanonicalOriginalOverlapHomEquiv_restrict]
    rfl
  have hS : IsUnit (if i then (1 : L (K := K)) else α) := by
    cases i
    · exact (LaurentPolynomial.isUnit_T (R := K) (-2)).neg
    · exact isUnit_one
  have hh := DFunLike.congr_fun h (res f M i z)
  rw [heq s, heq t] at hh
  exact hS.mul_left_cancel hh

private theorem globalReadout_exists (l : actualFiniteProjectiveLine_residueDual f M) :
    ∃ s : HomSection X M (ω f F) ⊤, globalReadout f F M hC s = l.val := by
  obtain ⟨s₀, h₀⟩ := chartPreimage_exists f F M hC false
    ((β (K := K)) • l.val) (regular_chart_reciprocal f M l)
  obtain ⟨s₁, h₁⟩ := chartPreimage_exists f F M hC true
    l.val (regular_chart_positive f M l)
  have hCompat : homRestriction f F M false s₀ = homRestriction f F M true s₁ := by
    apply (readout f F M hC true).injective
    rw [h₁, actualCanonicalOriginalOverlapHomEquiv_coordinateChange f F M
      (hC false) (hC true), h₀, ← mul_smul, α_mul_β, one_smul]
  let G₀ := G f F M
  let δ := actualTwoOpenDifference G₀ (U f)
  have hZero : δ (s₀, s₁) = 0 := by
    apply sub_eq_zero.mpr
    let e := G₀.obj.mapIso (eqToIso (overlap_eq f).symm).op
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    change e.hom ((G₀.obj.map (homOfLE inf_le_right).op) s₁) =
      e.hom ((G₀.obj.map (homOfLE inf_le_left).op) s₀)
    have he : V f ≤ U f false ⊓ U f true := (overlap_eq f).ge
    change restrict X M (ω f F) he (restrict X M (ω f F) inf_le_right s₁) =
      restrict X M (ω f F) he (restrict X M (ω f F) inf_le_left s₀)
    rw [restrict_comp, restrict_comp]
    exact hCompat.symm
  obtain ⟨s, _, hs⟩ :=
    exists_topSection_of_actualTwoOpenDifference_zero G₀ (U f) (sourceCharts_cover f) hZero
  refine ⟨s, ?_⟩
  rw [globalReadout_chart f F M hC true]
  simp only [ite_true, one_smul]
  change topRestriction f F M true s = s₁ at hs
  rw [hs, h₁]

local instance globalHomOverlapAlgebra : Algebra (C₀ (K := K)) (D f) :=
  (f.app (W (K := K))).hom.toAlgebra
local instance globalHomOverlapDualModule :
    Module (D f) (Module.Dual (C₀ (K := K)) (D f)) :=
  actualFiniteAlgebraDualModule

local instance globalHomLaurentAlgebra : Algebra (L (K := K)) (D f) :=
  (actualLineOverlapCoefficient f).toAlgebra
local instance globalHomLaurentDualModule : Module (D f) (Module.Dual (L (K := K)) (D f)) :=
  actualFiniteAlgebraDualModule

private abbrev Z (W : X.Opens) := (G f F M).obj.obj (op W)

set_option maxHeartbeats 1800000 in
-- Retain the actual ground action through the two exact original affine evaluations.
private def globalReadoutLinear : Z f F M ⊤ →ₗ[K] Module.Dual (L (K := K)) Γ(M, V f) := by
  let res₀ := ((G f F M).obj.map (homOfLE (show V f ≤ ⊤ from le_top)).op).hom
  let e₀ := actualAffineHomSectionEquiv M (ω f F)
    ((isAffineOpen_opensRange (lineOverlap K)).preimage f)
  let e₁ := actualCanonicalFiniteDualLaurentOverlapEquiv f F true (hC true)
  let e₂ := actualFiniteProjectiveLineLaurentCoefficientDualEquiv f
  refine
    { toFun := globalReadout f F M hC
      map_add' := ?_
      map_smul' := ?_ }
  · intro s t
    apply LinearMap.ext
    intro z
    change readout f F M hC true (res₀ (s + t)) z = _
    rw [map_add]
    simp only [readout, actualCanonicalOriginalOverlapHomEquiv_apply,
      ← actualAffineHomSectionEquiv_apply M (ω f F)
        ((isAffineOpen_opensRange (lineOverlap K)).preimage f),
      map_add, LinearMap.add_apply]
    rfl
  · intro k s
    apply LinearMap.ext
    intro z
    change readout f F M hC true (res₀ (k • s)) z = k • readout f F M hC true (res₀ s) z
    rw [map_smul]
    change e₂ (e₁ (e₀ (k • res₀ s) z)) 1 = k • e₂ (e₁ (e₀ (res₀ s) z)) 1
    rw [affineGroundModuleSheafFunctor_smul (f ≫ lineStructureMorphism K) (H f F M)]
    let t : HomSection X M (ω f F) (V f) := res₀ s
    change e₂ (e₁ (e₀ (affineGroundConstants (f ≫ lineStructureMorphism K) (V f) k •
      t) z)) 1 = _
    rw [actualLineOverlapCoefficient_ground, map_smul, LinearMap.smul_apply,
      map_smul, map_smul, actualFiniteAlgebraDualModule_smul_apply, mul_one]
    have hCoef : actualLineOverlapCoefficient f (LaurentPolynomial.C k) =
        (LaurentPolynomial.C k : L (K := K)) • (1 : D f) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hCoef, map_smul, LaurentPolynomial.C_eq_algebraMap, IsScalarTower.algebraMap_smul]

include hC in
/-- The true original sheaf of Hom into the canonical module has the
regular Laurent dual of the same original framed module as its genuine
global sections. -/
def actualCanonicalGlobalHomSectionsEquivRegularLaurentDual :
    Z f F M ⊤ ≃ₗ[K] actualFiniteProjectiveLine_residueDual f M := by
  let e := (globalReadoutLinear f F M hC).codRestrict _
    (globalReadout_regular f F M hC)
  apply LinearEquiv.ofBijective e
  constructor
  · intro s t h
    exact globalReadout_injective f F M hC (congrArg Subtype.val h)
  · intro l
    obtain ⟨s, hs⟩ := globalReadout_exists f F M hC l
    exact ⟨s, Subtype.ext hs⟩

include hC in
/-- For a framed original line, the actual Hom sections into the
canonical line give Serre duality against the native H¹ of that same
line, with the original Laurent residue pairing. -/
def actualCanonicalGlobalHomSectionsEquivNativeH1Dual
    {ι : Type} (W : ι → X.Opens)
    (E : ∀ i, M.over (W i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W i)))
    (hW : iSup W = ⊤) :
    Z f F M ⊤ ≃ₗ[K]
      (actualNativeAffineModuleCohomology (f ≫ lineStructureMorphism K) M 1 →ₗ[K] K) :=
  (actualCanonicalGlobalHomSectionsEquivRegularLaurentDual f F M hC).trans
    (actualFiniteProjectiveLine_genuineLaurentDualEquivNativeH1 f M W E hW)

open WP.Geometry.Prestable

/-- The genuine Hom and native H¹ duality holds on every original
proper prestable nodal field fibre equipped with these original frames. -/
theorem exists_actualPrestableCanonicalGlobalHomSectionsEquivNativeH1Dual
    [IsAlgClosed K] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (P : PrestableFieldFibre q g)
    (C : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (N : X.Modules) [N.IsQuasicoherent] {ι : Type} (W : ι → X.Opens)
    (E : ∀ i, N.over (W i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W i)))
    (hW : iSup W = ⊤) :
    Nonempty (((affineGroundModuleSheafFunctor q).obj
      (homSheaf X N (actualCanonicalModuleAtlasLine C))).obj.obj (op ⊤) ≃ₗ[K]
        (actualNativeAffineModuleCohomology q N 1 →ₗ[K] K)) := by
  obtain ⟨p, hq, hFin, hFlat, hOpen⟩ :=
    exists_actualNodalFiniteFlatProjection_fixedChartMonicCover q P
  let : IsFinite p := hFin
  let : Flat p := hFlat
  subst q
  have hC (i : Bool) (x : X) (hx : x ∈ U p i) :
      ∃ A : ActualProjectiveLineFixedChartMonicPresentation p i, p x ∈ A.val.openSet := by
    have hi := hOpen i
    change (⨆ A : ActualProjectiveLineFixedChartMonicPresentation p i, A.val.openSet) =
      (linePolynomialChart K i).opensRange at hi
    change p x ∈ (linePolynomialChart K i).opensRange at hx
    rw [← hi] at hx
    exact Opens.mem_iSup.mp hx
  exact ⟨actualCanonicalGlobalHomSectionsEquivNativeH1Dual p C N hC W E hW⟩

/-- If all actual morphisms from the given framed line to the original
canonical line vanish, then the original native H¹ of that line vanishes. -/
theorem actualPrestableCanonicalHomSubsingleton_nativeH1
    [IsAlgClosed K] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (P : PrestableFieldFibre q g)
    (C : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (N : X.Modules) [N.IsQuasicoherent] {ι : Type} (W : ι → X.Opens)
    (E : ∀ i, N.over (W i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W i)))
    (hW : iSup W = ⊤)
    (h : Subsingleton (HomSection X N (actualCanonicalModuleAtlasLine C) ⊤)) :
    Subsingleton (actualNativeAffineModuleCohomology q N 1) := by
  obtain ⟨e⟩ := exists_actualPrestableCanonicalGlobalHomSectionsEquivNativeH1Dual
    q P C N W E hW
  let G₀ := (affineGroundModuleSheafFunctor q).obj (homSheaf X N (actualCanonicalModuleAtlasLine C))
  let _ : Subsingleton (G₀.obj.obj (op ⊤)) := h
  refine ⟨fun a b => sub_eq_zero.mp ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  obtain ⟨s, rfl⟩ := e.surjective l
  rw [Subsingleton.elim s 0, map_zero]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
