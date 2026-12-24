import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedNativeH1Dual
import Papers.WP.Proof.AlgebraicGeometry.ActualFreeLaurentCechDualLattices

/-! Native first cohomology is paired with genuine Laurent-linear
functionals of the same original source overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K) (M : X.Modules)

private abbrev P := Polynomial K
private abbrev L := LaurentPolynomial K
private abbrev U (i : Bool) := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
private abbrev V := f ⁻¹ᵁ (lineOverlap K).opensRange
private abbrev C (i : Bool) := Γ(M, U f i)
private abbrev D := Γ(M, V f)
private abbrev hV (i : Bool) : V f ≤ U f i := f.preimage_mono (by
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right)
private abbrev chartP (i : Bool) : Module (P (K := K)) (C f M i) :=
  Module.compHom _ (actualLineChartCoefficient f i)
private abbrev chartK (i : Bool) : Module K (C f M i) :=
  Module.compHom _ ((actualLineChartCoefficient f i).comp Polynomial.C)
private abbrev overlapL : Module (L (K := K)) (D f M) :=
  Module.compHom _ (actualLineOverlapCoefficient f)
private abbrev overlapK : Module K (D f M) :=
  Module.compHom _ ((actualLineOverlapCoefficient f).comp LaurentPolynomial.C)
private abbrev res (i : Bool) := openModuleRestriction M (hV f i)

local instance fixedFalseGroundModule : Module K (C f M false) := chartK f M false
local instance fixedTrueGroundModule : Module K (C f M true) := chartK f M true

private def residue : L (K := K) →ₗ[K] K :=
  (Finsupp.lapply (-1)).comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

private abbrev delta := actualFiniteProjectiveLine_framedModuleGroundDifference f M

/-- Literal Laurent-linear functionals annihilating the actual two-open
difference under the residue of the original line coordinate. -/
def actualFiniteProjectiveLine_residueDual :
    letI := overlapL f M
    Submodule K (D f M →ₗ[L (K := K)] L (K := K)) := by
  let := overlapL f M
  let := chartK f M false
  let := chartK f M true
  let := overlapK f M
  exact
    { carrier := {l | ∀ z, (l (delta f M z)).coeff (-1) = 0}
      zero_mem' := by intro z; rfl
      add_mem' := by
        intro l m hl hm z
        change (residue (K := K)) (l (delta f M z) + m (delta f M z)) = 0
        rw [map_add]
        exact (congrArg₂ (· + ·) (hl z) (hm z)).trans (zero_add 0)
      smul_mem' := by
        intro k l hl z
        change (residue (K := K)) (k • l (delta f M z)) = 0
        rw [map_smul]
        exact smul_eq_zero.mpr (Or.inr (hl z)) }

private def pairing :
    letI := overlapL f M
    letI := overlapK f M
    (D f M →ₗ[L (K := K)] L (K := K)) →ₗ[K] (D f M →ₗ[K] K) := by
  let := overlapL f M
  let := overlapK f M
  let : IsScalarTower K (L (K := K)) (D f M) := IsScalarTower.of_compHom K _ _
  exact
    { toFun := fun l => (residue (K := K)).comp (l.restrictScalars K)
      map_add' l m := by ext z; exact map_add (residue (K := K)) (l z) (m z)
      map_smul' k l := by ext z; exact map_smul (residue (K := K)) k (l z) }

private def pairingOnCokernel :
    letI := overlapL f M
    letI := overlapK f M
    actualFiniteProjectiveLine_residueDual f M →ₗ[K] ((D f M ⧸ (delta f M).range) →ₗ[K] K) := by
  let := overlapL f M
  let := overlapK f M
  refine
    { toFun := fun l => (delta f M).range.liftQ (pairing f M l.val) (by
        rintro _ ⟨z, rfl⟩
        exact l.property z)
      map_add' l m := ?_
      map_smul' k l := ?_ }
  · apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (delta f M).range.mkQ_surjective x
    exact DFunLike.congr_fun (map_add (pairing f M) l.val m.val) z
  · apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (delta f M).range.mkQ_surjective x
    exact DFunLike.congr_fun (map_smul (pairing f M) k l.val) z

private theorem res_smul (i : Bool) (a : P (K := K)) (x : C f M i) :
    letI := chartP f M i
    letI := overlapL f M
    res f M i (a • x) = lineLaurentPolynomial K i a • res f M i x := by
  let := chartP f M i
  let := overlapL f M
  let j := linePolynomialChart K i
  let j' := lineOverlap K
  let c := affineImageSectionsIso j
  let d := affineImageSectionsIso j'
  let h : j'.opensRange ≤ j.opensRange := by
    dsimp only [j', j]
    rw [lineOverlap_range]
    cases i
    · exact inf_le_left
    · exact inf_le_right
  let r := (projectiveLine K).presheaf.map (homOfLE h).op
  have hn := ConcreteCategory.congr_hom (lineOverlap_sections K i h) (c.inv a)
  change d.hom (r (c.inv a)) = lineLaurentPolynomial K i (c.hom (c.inv a)) at hn
  rw [Iso.inv_hom_id_apply] at hn
  have he : r (c.inv a) = d.inv (lineLaurentPolynomial K i a) := by
    apply (ConcreteCategory.bijective_of_isIso d.hom).injective
    rw [hn, Iso.inv_hom_id_apply]
  change res f M i (f.app j.opensRange (c.inv a) • x) =
    f.app j'.opensRange (d.inv (lineLaurentPolynomial K i a)) • res f M i x
  rw [map_smulₛₗ, ← he]
  exact congrArg (· • res f M i x)
    ((ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) (c.inv a)).symm)

private theorem lineLaurent_X (i : Bool) :
    lineLaurentPolynomial K i Polynomial.X = (T (if i then 1 else -1) : L (K := K)) := by
  cases i
  · rw [lineLaurent_negative, RingHom.comp_apply, lineLaurent_positive]
    simp
  · rw [lineLaurent_positive]
    simp

private theorem residuePower (l : letI := overlapL f M; D f M →ₗ[L (K := K)] L (K := K))
    (i : Bool) (x : C f M i) (n : ℕ) :
    letI := overlapL f M
    letI := chartP f M i
    actualLaurentResiduePairing (l (res f M i x)) (T (if i then (n : ℤ) else -(n : ℤ))) =
      (l (res f M i ((Polynomial.X : P (K := K)) ^ n • x))).coeff (-1) := by
  let := overlapL f M
  let := chartP f M i
  have h := res_smul f M i (Polynomial.X ^ n) x
  rw [map_pow, lineLaurent_X, T_pow] at h
  have hi : (n : ℤ) * (if i then 1 else -1) = (if i then (n : ℤ) else -(n : ℤ)) := by
    cases i <;> simp
  rw [hi] at h
  rw [h, map_smul, smul_eq_mul, mul_comm (T _)]
  rfl

set_option maxHeartbeats 1000000 in
-- Read the two literal chart images using their positive and reciprocal variables.
/-- Regularity of the actual Laurent coefficient in the original line
differential frame is equivalent to annihilating the actual difference. -/
theorem actualFiniteProjectiveLine_residueDual_mem_iff_regular
    (l : letI := overlapL f M; D f M →ₗ[L (K := K)] L (K := K)) :
    letI := overlapL f M
    l ∈ actualFiniteProjectiveLine_residueDual f M ↔
      (∀ x : C f M true, ∀ k < 0, (l (res f M true x)).coeff k = 0) ∧
      (∀ x : C f M false, ∀ k ≥ -1, (l (res f M false x)).coeff k = 0) := by
  let := overlapL f M
  change (∀ z : C f M false × C f M true,
    (l (-(res f M false z.1) + res f M true z.2)).coeff (-1) = 0) ↔ _
  constructor
  · intro h
    have hP (x : C f M true) : (l (res f M true x)).coeff (-1) = 0 := by
      have hz := h (0, x)
      simpa only [map_zero, neg_zero, zero_add] using hz
    have hN (x : C f M false) : (l (res f M false x)).coeff (-1) = 0 := by
      have hz := h (x, 0)
      change (residue (K := K)) (l (-(res f M false x) + res f M true 0)) = 0 at hz
      change (residue (K := K)) (l (res f M false x)) = 0
      simpa only [map_zero, add_zero, map_neg, neg_eq_zero] using hz
    exact ⟨fun x => (actualLaurentResiduePairing_annihilator_nonnegative
        (l (res f M true x))).mp fun n => (residuePower f M l true x n).trans (hP _),
      fun x => (actualLaurentResiduePairing_annihilator_nonpositive
        (l (res f M false x))).mp fun n => (residuePower f M l false x n).trans (hN _)⟩
  · rintro ⟨hP, hN⟩ ⟨x, y⟩
    change (residue (K := K)) (l (-(res f M false x) + res f M true y)) = 0
    rw [map_add, map_neg, map_add, map_neg]
    have h₁ : (residue (K := K)) (l (res f M false x)) = 0 := hN x (-1) le_rfl
    have h₂ : (residue (K := K)) (l (res f M true y)) = 0 := hP y (-1) (by omega)
    rw [h₁, h₂, neg_zero, add_zero]

variable [IsFinite f] [Flat f] [M.IsQuasicoherent]

private abbrev E (J : Type) := J →₀ L (K := K)
private abbrev A (J : Type) := J × ℤ →₀ K
private abbrev PS (J : Type) := Finsupp.supported K K {p : J × ℤ | 0 ≤ p.2}
private abbrev NS (J : Type) := Finsupp.supported K K {p : J × ℤ | p.2 ≤ 0}

private theorem coeff_embedding {J : Type} (i : Bool) (x : J →₀ P (K := K)) :
    (actualPolynomialLaurentChartCoordinates i x : A (K := K) J) =
      actualFreeLaurentCoefficients
        (Finsupp.mapRange (lineLaurentPolynomial K i) (map_zero _) x) := by
  rw [actualPolynomialLaurentChartCoordinates_restrict]
  apply congrArg (actualFreeLaurentCoefficients (J := J) (R := K))
  apply Finsupp.ext
  intro j
  cases i
  · simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      lineLaurent_negative, lineLaurent_positive, RingHom.comp_apply,
      LaurentPolynomial.algebraMap_eq_toLaurent]
    rfl
  · simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      lineLaurent_positive, LaurentPolynomial.algebraMap_eq_toLaurent]
    rfl

set_option maxHeartbeats 1700000 in
-- Compare both literal affine restriction maps through their localized bases.
private theorem exists_laurent_model {ι : Type} (W : ι → X.Opens)
    (F : ∀ i, M.over (W i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W i)))
    (hW : iSup W = ⊤) :
    letI := chartK f M false
    letI := chartK f M true
    letI := overlapL f M
    letI := overlapK f M
    letI := IsScalarTower.of_compHom K (L (K := K)) (D f M)
    ∃ (n : ℕ) (e : D f M ≃ₗ[L (K := K)] E (K := K) (Fin n))
      (g : E (K := K) (Fin n) ≃ₗ[L (K := K)] E (K := K) (Fin n))
      (s : (C f M false × C f M true) ≃ₗ[K] (PS (K := K) (Fin n) × NS (K := K) (Fin n))),
      ∀ z : C f M false × C f M true, -actualFreeLaurentCoefficients (e (delta f M z)) =
        actualTwoOpenSupportedDifference {p : Fin n × ℤ | 0 ≤ p.2}
          {p : Fin n × ℤ | p.2 ≤ 0} (actualFreeLaurentTransitionInCoefficients g) (s z) := by
  let := chartP f M false
  let := chartP f M true
  let := chartK f M false
  let := chartK f M true
  let := overlapL f M
  let := overlapK f M
  let : IsScalarTower K (P (K := K)) (C f M false) := IsScalarTower.of_compHom K _ _
  let : IsScalarTower K (P (K := K)) (C f M true) := IsScalarTower.of_compHom K _ _
  obtain ⟨n, h⟩ := actualFiniteFlatProjectiveLine_framedModule_exists_chartBases f M W F hW
  let bP := (h true).some
  let bN := (h false).some
  let eP := (actualFiniteProjectiveLine_framedModule_localizedBasis f M true bP).repr
  let eN := (actualFiniteProjectiveLine_framedModule_localizedBasis f M false bN).repr
  let g := eN.symm.trans eP
  let cp := (bP.repr.restrictScalars K).trans (actualPolynomialLaurentChartCoordinates true)
  let cn := (bN.repr.restrictScalars K).trans (actualPolynomialLaurentChartCoordinates false)
  refine ⟨n, eP, g, (LinearEquiv.prodComm K _ _).trans (cp.prodCongr cn), fun z => ?_⟩
  have hp : actualFreeLaurentCoefficients (eP (res f M true z.2)) = cp z.2 := by
    rw [show eP (res f M true z.2) = _ from
      actualFiniteProjectiveLine_framedModule_actualOverlapBasis_readout f M true bP z.2]
    exact (coeff_embedding true (bP.repr z.2)).symm
  have hn : actualFreeLaurentCoefficients (eN (res f M false z.1)) = cn z.1 := by
    rw [show eN (res f M false z.1) = _ from
      actualFiniteProjectiveLine_framedModule_actualOverlapBasis_readout f M false bN z.1]
    exact (coeff_embedding false (bN.repr z.1)).symm
  have hn' : actualFreeLaurentCoefficients (eP (res f M false z.1)) =
      actualFreeLaurentTransitionInCoefficients g (cn z.1 : A (K := K) (Fin n)) := by
    change actualFreeLaurentCoefficients (eP (res f M false z.1)) =
      actualFreeLaurentCoefficients (eP (eN.symm (actualFreeLaurentCoefficients.symm
        (cn z.1 : A (K := K) (Fin n)))))
    rw [← hn, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  change -actualFreeLaurentCoefficients (eP (-(res f M false z.1) + res f M true z.2)) =
    -(cp z.2 : A (K := K) (Fin n)) + actualFreeLaurentTransitionInCoefficients g (cn z.1)
  rw [map_add, map_neg, map_add, map_neg, hn', hp]
  abel

set_option maxHeartbeats 1600000 in
-- Transport the finite Laurent residue representative to the original overlap.
private theorem pairingOnCokernel_bijective {ι : Type} (W : ι → X.Opens)
    (F : ∀ i, M.over (W i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W i)))
    (hW : iSup W = ⊤) :
    letI := overlapL f M
    letI := overlapK f M
    Function.Bijective (pairingOnCokernel f M) := by
  let := overlapL f M
  let := overlapK f M
  let : IsScalarTower K (L (K := K)) (D f M) := IsScalarTower.of_compHom K _ _
  let μ := delta f M
  refine ⟨?_, ?_⟩
  · intro l m h
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    apply LaurentPolynomial.ext
    intro k
    let d : ℤ := -1 - k
    have hv := DFunLike.congr_fun h (μ.range.mkQ ((T d : L (K := K)) • z))
    change (l.val ((T d : L (K := K)) • z)).coeff (-1) =
      (m.val ((T d : L (K := K)) • z)).coeff (-1) at hv
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (T d), mul_comm (T d)] at hv
    change actualLaurentResiduePairing (l.val z) (T d) =
      actualLaurentResiduePairing (m.val z) (T d) at hv
    rw [actualLaurentResiduePairing_T, actualLaurentResiduePairing_T,
      show (-1 : ℤ) - d = k by dsimp [d]; omega] at hv
    exact hv
  · intro φ
    obtain ⟨n, e, g, s, hs⟩ := exists_laurent_model f M W F hW
    let T' := actualFreeLaurentTransitionInCoefficients g
    let δ := actualTwoOpenSupportedDifference {p : Fin n × ℤ | 0 ≤ p.2}
      {p : Fin n × ℤ | p.2 ≤ 0} T'
    let ed := ((e.restrictScalars K).trans actualFreeLaurentCoefficients).trans (LinearEquiv.neg K)
    have hδ (z : C f M false × C f M true) : ed (μ z) = δ (s z) := hs z
    have hRange : μ.range.map ed.toLinearMap = δ.range := by
      ext z
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨s v, (hδ v).symm⟩
      · rintro ⟨v, rfl⟩
        obtain ⟨w, rfl⟩ := s.surjective v
        exact ⟨μ w, ⟨w, rfl⟩, hδ w⟩
    let E' := Submodule.Quotient.equiv μ.range δ.range ed hRange
    let φ' := φ.comp E'.symm.toLinearMap
    obtain ⟨a, ha⟩ :=
      (actualLaurentCechResidueDualEquiv T' (actualFreeLaurentTransition_shifts g)).surjective φ'
    let l := -((actualFreeLaurentFunctional a.val).comp e.toLinearMap)
    have hl (z : D f M) : (l z).coeff (-1) = φ (μ.range.mkQ z) := by
      have hv := DFunLike.congr_fun ha (δ.range.mkQ (ed z))
      change actualLaurentCoordinateResidue a.val (ed z) = φ (E'.symm (E' (μ.range.mkQ z))) at hv
      rw [LinearEquiv.symm_apply_apply] at hv
      change actualLaurentCoordinateResidue a.val (-(actualFreeLaurentCoefficients (e z))) = _ at hv
      rw [map_neg, ← actualFreeLaurentFunctional_residue] at hv
      exact hv
    refine ⟨⟨l, fun z => ?_⟩, ?_⟩
    · have hz : μ.range.mkQ (μ z) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨z, rfl⟩
      rw [hl, hz, map_zero]
    · apply LinearMap.ext
      intro x
      obtain ⟨z, rfl⟩ := μ.range.mkQ_surjective x
      exact hl z

/-- The exact residue pairing identifies the genuine Laurent
functionals of the original overlap with the dual of native H¹. -/
def actualFiniteProjectiveLine_genuineLaurentDualEquivNativeH1
    {ι : Type} (W : ι → X.Opens)
    (F : ∀ i, M.over (W i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W i)))
    (hW : iSup W = ⊤) :
    letI := overlapL f M
    actualFiniteProjectiveLine_residueDual f M ≃ₗ[K]
      (actualNativeAffineModuleCohomology (f ≫ lineStructureMorphism K) M 1 →ₗ[K] K) := by
  let := overlapL f M
  let := overlapK f M
  let e := actualFiniteProjectiveLine_framedModuleGroundDifferenceEquivNativeH1 f M
  exact (LinearEquiv.ofBijective (pairingOnCokernel f M)
    (pairingOnCokernel_bijective f M W F hW)).trans
      (LinearEquiv.arrowCongr e (LinearEquiv.refl K K))

/-- The comparison evaluates by the residue of the literal original
Laurent-linear functional on the original Čech representative. -/
theorem actualFiniteProjectiveLine_genuineLaurentDualEquivNativeH1_apply
    {ι : Type} (W : ι → X.Opens)
    (F : ∀ i, M.over (W i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W i)))
    (hW : iSup W = ⊤)
    (l : actualFiniteProjectiveLine_residueDual f M) (z : D f M) :
    letI := overlapL f M
    letI := overlapK f M
    actualFiniteProjectiveLine_genuineLaurentDualEquivNativeH1 f M W F hW l
      (actualFiniteProjectiveLine_framedModuleGroundDifferenceEquivNativeH1 f M
        ((delta f M).range.mkQ z)) = (l.val z).coeff (-1) := by
  let := overlapL f M
  let := overlapK f M
  let e := actualFiniteProjectiveLine_framedModuleGroundDifferenceEquivNativeH1 f M
  change (pairingOnCokernel f M l) (e.symm (e ((delta f M).range.mkQ z))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end WP.AlgebraicGeometry.ProjectiveH1
