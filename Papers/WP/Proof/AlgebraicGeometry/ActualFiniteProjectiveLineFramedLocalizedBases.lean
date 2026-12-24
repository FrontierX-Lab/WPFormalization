import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedChartFree
import Papers.WP.Proof.AlgebraicGeometry.ActualPolynomialLaurentChartCoordinates
import Mathlib.RingTheory.Localization.Module

/-! Polynomial bases on the two actual inverse-image opens extend to
bases on the same Laurent overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev O (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W (K : Type) [Field K] := (lineOverlap K).opensRange

private theorem overlap_le (i : Bool) : W K ≤ O K i := by
  change (lineOverlap K).opensRange ≤ O K i
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev U (f : X ⟶ projectiveLine K) (i : Bool) := f ⁻¹ᵁ O K i
private abbrev V (f : X ⟶ projectiveLine K) := f ⁻¹ᵁ W K
private abbrev A (f : X ⟶ projectiveLine K) (i : Bool) := Γ(X, U f i)
private abbrev B (f : X ⟶ projectiveLine K) := Γ(X, V f)

private abbrev hle (f : X ⟶ projectiveLine K) (i : Bool) : V f ≤ U f i :=
  f.preimage_mono (overlap_le i)

private abbrev r (f : X ⟶ projectiveLine K) (i : Bool) : A f i →+* B f :=
  openCoefficientRestriction (hle f i)

/-- The Laurent ring acts through the actual overlap map. -/
def actualLineOverlapCoefficient (f : X ⟶ projectiveLine K) : LaurentPolynomial K →+* B f :=
  ((affineImageSectionsIso (lineOverlap K)).inv ≫ f.app (W K)).hom

set_option maxHeartbeats 800000 in
-- Keep the actual chart and overlap ring maps through the isomorphism comparison.
private theorem coordinate_restrict (f : X ⟶ projectiveLine K) (i : Bool)
    (x : Polynomial K) :
    r f i (actualLineChartCoefficient f i x) =
      actualLineOverlapCoefficient f (lineLaurentPolynomial K i x) := by
  let cp := affineImageSectionsIso (linePolynomialChart K i)
  let cl := affineImageSectionsIso (lineOverlap K)
  let h := overlap_le (K := K) i
  let q := (projectiveLine K).presheaf.map (homOfLE h).op
  have he := ConcreteCategory.congr_hom (lineOverlap_sections K i h) (cp.inv x)
  change cl.hom (q (cp.inv x)) = lineLaurentPolynomial K i (cp.hom (cp.inv x)) at he
  have hc : cp.hom (cp.inv x) = x := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  rw [hc] at he
  have hq : q (cp.inv x) = cl.inv (lineLaurentPolynomial K i x) := by
    have h' := congrArg (fun z => cl.inv z) he
    simpa only [← ConcreteCategory.comp_apply, Category.assoc, Iso.hom_inv_id,
      Category.comp_id,
      ConcreteCategory.id_apply] using h'
  have hn := (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) (cp.inv x)).symm
  change r f i (f.app (O K i) (cp.inv x)) = f.app (W K) (q (cp.inv x)) at hn
  change _ = f.app (W K) (cl.inv (lineLaurentPolynomial K i x))
  rw [actualLineChartCoefficient, CommRingCat.hom_comp, RingHom.comp_apply, hn, hq]

private abbrev C (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) := Γ(M, U f i)
private abbrev D (f : X ⟶ projectiveLine K) (M : X.Modules) := Γ(M, V f)

private abbrev chartCoeffModule (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    Module (Polynomial K) (C f M i) :=
  Module.compHom _ (actualLineChartCoefficient f i)

private abbrev overlapCoeffModule (f : X ⟶ projectiveLine K) (M : X.Modules) :
    Module (LaurentPolynomial K) (D f M) :=
  Module.compHom _ (actualLineOverlapCoefficient f)

private abbrev overlapPolynomialModule (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    Module (Polynomial K) (D f M) :=
  Module.compHom _ ((actualLineOverlapCoefficient f).comp (lineLaurentPolynomial K i))

private def polyRes (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    letI := chartCoeffModule f M i
    letI := overlapPolynomialModule f M i
    C f M i →ₗ[Polynomial K] D f M := by
  let : Module (Polynomial K) (C f M i) := chartCoeffModule f M i
  let : Module (Polynomial K) (D f M) := overlapPolynomialModule f M i
  refine ⟨(openModuleRestriction M (hle f i)).toAddHom, fun x z => ?_⟩
  change openModuleRestriction M (hle f i) (actualLineChartCoefficient f i x • z) =
    actualLineOverlapCoefficient f (lineLaurentPolynomial K i x) •
      openModuleRestriction M (hle f i) z
  rw [map_smulₛₗ]
  change r f i (actualLineChartCoefficient f i x) • _ = _
  rw [coordinate_restrict]

set_option maxHeartbeats 900000 in
-- This uses the actual coefficient action obtained by restricting the original sheaf map.
private theorem polyRes_localizes (f : X ⟶ projectiveLine K) [IsFinite f]
    (M : X.Modules) [M.IsQuasicoherent] (i : Bool) :
    letI := chartCoeffModule f M i
    letI := overlapPolynomialModule f M i
    IsLocalizedModule.Away (Polynomial.X : Polynomial K) (polyRes f M i) := by
  let P := Polynomial K
  let : Algebra P (A f i) := (actualLineChartCoefficient f i).toAlgebra
  let : Module (A f i) (D f M) := Module.compHom _ (r f i)
  let : Module P (C f M i) := chartCoeffModule f M i
  let : Module P (D f M) := overlapPolynomialModule f M i
  let : IsScalarTower P (A f i) (C f M i) := IsScalarTower.of_compHom P (A f i) (C f M i)
  let : IsScalarTower P (A f i) (D f M) :=
    ⟨fun x a z => by
      change r f i (x • a) • z = actualLineOverlapCoefficient f (lineLaurentPolynomial K i x) •
        (r f i a • z)
      rw [Algebra.smul_def, map_mul, mul_smul]
      change r f i (actualLineChartCoefficient f i x) • _ = _
      rw [coordinate_restrict]⟩
  let x := actualLineChartCoefficient f i (Polynomial.X : P)
  have hx : X.basicOpen x = V f := by
    change X.basicOpen (f.app (O K i) (linePositivePowerChartCoordinate K i)) = _
    rw [← Scheme.preimage_basicOpen]
    rw [show (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K i) = W K by
      simpa using linePositivePowerChartCoordinate_basicOpen K i Nat.zero_lt_one]
  have hA : IsAffineOpen (U f i) :=
    (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f
  have hLocal (Z : X.Opens) (e : Z = X.basicOpen x) (le : Z ≤ U f i) :
      letI := Module.compHom Γ(M, Z) (openCoefficientRestriction le)
      IsLocalizedModule.Away x (actualAffineModuleRestriction M Z le) := by
    subst Z
    exact actualAffineOpenModule_basicOpenLocalization hA M x
  let : IsLocalizedModule.Away x
      (actualAffineModuleRestriction M (V f) (hle f i)) := hLocal _ hx.symm (hle f i)
  exact IsLocalizedModule.restrictScalars_powers (Polynomial.X : P)
    (actualAffineModuleRestriction M (V f) (hle f i))

private theorem laurent_localization (i : Bool) :
    letI := (lineLaurentPolynomial K i).toAlgebra
    IsLocalization.Away (Polynomial.X : Polynomial K) (LaurentPolynomial K) := by
  cases i
  · let e := (LaurentPolynomial.invert (R := K)).toRingEquiv
    have h := (IsLocalization.isLocalization_iff_of_ringEquiv
      (Submonoid.powers (Polynomial.X : Polynomial K)) e).mp
      (LaurentPolynomial.isLocalization (R := K))
    rw [lineLaurent_negative K, lineLaurent_positive K]
    exact h
  · have h : (algebraMap (Polynomial K) (LaurentPolynomial K)).toAlgebra =
        LaurentPolynomial.algebraPolynomial K := by
      apply Algebra.algebra_ext
      intro x
      rfl
    rw [lineLaurent_positive K]
    change @IsLocalization.Away _ _ _ _ _
      ((algebraMap (Polynomial K) (LaurentPolynomial K)).toAlgebra)
    rw [h]
    exact LaurentPolynomial.isLocalization

/-- A chosen basis in the actual (i)-th polynomial chart gives its
localized actual basis in the unique Laurent overlap. -/
def actualFiniteProjectiveLine_framedModule_localizedBasis
    (f : X ⟶ projectiveLine K) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]
    (i : Bool) {J : Type}
    (b : letI := chartCoeffModule f M i
      Module.Basis J (Polynomial K) (C f M i)) :
    letI := overlapCoeffModule f M
    Module.Basis J (LaurentPolynomial K) (D f M) := by
  let P := Polynomial K
  let L := LaurentPolynomial K
  let : Algebra P L := (lineLaurentPolynomial K i).toAlgebra
  let : Module P (C f M i) := chartCoeffModule f M i
  let : Module P (D f M) := overlapPolynomialModule f M i
  let : Module L (D f M) := overlapCoeffModule f M
  let : IsScalarTower P L (D f M) :=
    ⟨fun x a z => by
      change actualLineOverlapCoefficient f (x • a) • z =
        actualLineOverlapCoefficient f (lineLaurentPolynomial K i x) •
          (actualLineOverlapCoefficient f a • z)
      rw [Algebra.smul_def, show algebraMap P L x = lineLaurentPolynomial K i x from rfl,
        map_mul, mul_smul]⟩
  let : IsLocalization.Away (Polynomial.X : P) L := laurent_localization i
  let : IsLocalizedModule.Away (Polynomial.X : P) (polyRes f M i) := polyRes_localizes f M i
  exact b.ofIsLocalizedModule L (Submonoid.powers (Polynomial.X : P)) (polyRes f M i)

private theorem basis_repr_restrict (f : X ⟶ projectiveLine K) [IsFinite f]
    (M : X.Modules) [M.IsQuasicoherent] (i : Bool) {J : Type}
    (b : letI := chartCoeffModule f M i
      Module.Basis J (Polynomial K) (C f M i)) (x : C f M i) (j : J) :
    letI := chartCoeffModule f M i
    letI := overlapCoeffModule f M
    letI := overlapPolynomialModule f M i
    (actualFiniteProjectiveLine_framedModule_localizedBasis
      f M i b).repr (polyRes f M i x) j = lineLaurentPolynomial K i (b.repr x j) := by
  unfold actualFiniteProjectiveLine_framedModule_localizedBasis
  rw [Module.Basis.ofIsLocalizedModule_repr_apply]
  rfl

/-- The literal restriction from either chart has polynomial
coordinates in the actual localized Laurent basis. -/
theorem actualFiniteProjectiveLine_framedModule_actualOverlapBasis_readout
    (f : X ⟶ projectiveLine K) [IsFinite f] (M : X.Modules) [M.IsQuasicoherent]
    (i : Bool) {J : Type}
    (b : letI := chartCoeffModule f M i
      Module.Basis J (Polynomial K) (C f M i)) (x : C f M i) :
    letI := chartCoeffModule f M i
    letI := overlapCoeffModule f M
    (actualFiniteProjectiveLine_framedModule_localizedBasis f M i b).repr
      (openModuleRestriction M (hle f i) x) =
        Finsupp.mapRange (lineLaurentPolynomial K i) (map_zero _) (b.repr x) := by
  let := chartCoeffModule f M i
  let := overlapCoeffModule f M
  apply Finsupp.ext
  intro j
  rw [Finsupp.mapRange_apply]
  exact basis_repr_restrict f M i b x j

/-- The two genuine affine chart modules have polynomial bases indexed
by the same finite type, as their localized bases share the actual
Laurent overlap module. -/
theorem actualFiniteFlatProjectiveLine_framedModule_exists_chartBases
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f]
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (W₀ : ι → X.Opens)
    (F : ∀ i, M.over (W₀ i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W₀ i)))
    (hCover : iSup W₀ = ⊤) :
    ∃ n : ℕ, ∀ i : Bool,
      Nonempty (letI := chartCoeffModule f M i
        Module.Basis (Fin n) (Polynomial K) (C f M i)) := by
  let R := Polynomial K
  let L := LaurentPolynomial K
  let : Module R (C f M false) := chartCoeffModule f M false
  let : Module R (C f M true) := chartCoeffModule f M true
  let : Module L (D f M) := overlapCoeffModule f M
  let finiteFree (i : Bool) :=
    actualFiniteFlatProjectiveLine_framedModuleChart_finiteFree f M W₀ F hCover i
  let : Module.Finite R (C f M false) := (finiteFree false).1
  let : Module.Free R (C f M false) := (finiteFree false).2
  let : Module.Finite R (C f M true) := (finiteFree true).1
  let : Module.Free R (C f M true) := (finiteFree true).2
  let n := Module.finrank R (C f M true)
  let bP := Module.finBasis R (C f M true)
  let eP := actualFiniteProjectiveLine_framedModule_localizedBasis f M true bP
  let b₀ := Module.finBasis R (C f M false)
  let e₀ := actualFiniteProjectiveLine_framedModule_localizedBasis f M false b₀
  have hn : Module.finrank R (C f M false) = n := by
    calc
      Module.finrank R (C f M false) = Module.finrank L (D f M) := by
        rw [Module.finrank_eq_card_basis e₀, Fintype.card_fin]
      _ = n := by rw [Module.finrank_eq_card_basis eP, Fintype.card_fin]
  refine ⟨n, fun i => ?_⟩
  cases i
  · exact ⟨Module.finBasisOfFinrankEq R (C f M false) hn⟩
  · exact ⟨bP⟩

private abbrev chartGroundModule (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    Module K (C f M i) :=
  Module.compHom _ ((actualLineChartCoefficient f i).comp Polynomial.C)

private abbrev overlapGroundModule (f : X ⟶ projectiveLine K) (M : X.Modules) :
    Module K (D f M) :=
  Module.compHom _ ((actualLineOverlapCoefficient f).comp LaurentPolynomial.C)

private theorem lineLaurent_constant (i : Bool) (a : K) :
    lineLaurentPolynomial K i (Polynomial.C a) = LaurentPolynomial.C a := by
  cases i
  · rw [lineLaurent_negative, RingHom.comp_apply, lineLaurent_positive]
    simp
  · rw [lineLaurent_positive]
    simp

private def groundRes (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :
    letI := chartGroundModule f M i
    letI := overlapGroundModule f M
    C f M i →ₗ[K] D f M := by
  let : Module K (C f M i) := chartGroundModule f M i
  let : Module K (D f M) := overlapGroundModule f M
  exact ⟨(openModuleRestriction M (hle f i)).toAddHom, fun a x => by
    change openModuleRestriction M (hle f i)
        (actualLineChartCoefficient f i (Polynomial.C a) • x) =
      actualLineOverlapCoefficient f (LaurentPolynomial.C a) •
        openModuleRestriction M (hle f i) x
    rw [map_smulₛₗ]
    change r f i (actualLineChartCoefficient f i (Polynomial.C a)) • _ = _
    rw [coordinate_restrict, lineLaurent_constant]⟩

/-- The difference of the two actual affine section restrictions in the
coefficient action from the genuine projection to the line. -/
def actualFiniteProjectiveLine_framedModuleGroundDifference
    (f : X ⟶ projectiveLine K) (M : X.Modules) :
    letI := chartGroundModule f M false
    letI := chartGroundModule f M true
    letI := overlapGroundModule f M
    C f M false × C f M true →ₗ[K] D f M := by
  let : Module K (C f M false) := chartGroundModule f M false
  let : Module K (C f M true) := chartGroundModule f M true
  let : Module K (D f M) := overlapGroundModule f M
  exact (-groundRes f M false).coprod (groundRes f M true)

private theorem laurent_read_chart (i : Bool) {J : Type} (m : J →₀ Polynomial K) :
    (actualPolynomialLaurentChartCoordinates i m : J × ℤ →₀ K) =
      actualFreeLaurentCoefficients (Finsupp.mapRange.linearMap
        (if i then Polynomial.toLaurentAlg.toLinearMap
          else LaurentPolynomial.invert.toLinearMap.comp Polynomial.toLaurentAlg.toLinearMap) m) :=
  actualPolynomialLaurentChartCoordinates_restrict i m

private theorem laurentEmbed_read_chart (i : Bool) {J : Type} (m : J →₀ Polynomial K) :
    (actualPolynomialLaurentChartCoordinates i m : J × ℤ →₀ K) =
      actualFreeLaurentCoefficients
        (Finsupp.mapRange (lineLaurentPolynomial K i) (map_zero _) m) := by
  rw [laurent_read_chart]
  apply congrArg (actualFreeLaurentCoefficients (J := J) (R := K))
  ext j
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_apply, LinearMap.comp_apply,
      AlgHom.coe_toLinearMap, Polynomial.toLaurentAlg_apply, lineLaurent_negative,
      lineLaurent_positive, RingHom.comp_apply,
      LaurentPolynomial.algebraMap_eq_toLaurent]
    rfl
  · simp only [↓reduceIte, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      AlgHom.coe_toLinearMap, Polynomial.toLaurentAlg_apply, lineLaurent_positive,
      LaurentPolynomial.algebraMap_eq_toLaurent]

set_option maxHeartbeats 2200000 in
-- The Laurent model compares the actual restriction maps with their literal signed coordinates.
/-- The genuine two-open difference is the signed Laurent difference for
the two localized actual polynomial bases. -/
theorem actualFiniteFlatProjectiveLine_framedModule_laurentDifference
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f]
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (W₀ : ι → X.Opens)
    (F : ∀ i, M.over (W₀ i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W₀ i)))
    (hCover : iSup W₀ = ⊤) :
    letI := chartGroundModule f M false
    letI := chartGroundModule f M true
    letI := overlapGroundModule f M
    ∃ (n : ℕ) (g : (Fin n →₀ LaurentPolynomial K) ≃ₗ[LaurentPolynomial K]
        (Fin n →₀ LaurentPolynomial K))
      (e₀ : (C f M false × C f M true) ≃ₗ[K]
        (Finsupp.supported K K {p : Fin n × ℤ | 0 ≤ p.2} ×
          Finsupp.supported K K {p : Fin n × ℤ | p.2 ≤ 0}))
      (e₁ : D f M ≃ₗ[K] (Fin n × ℤ →₀ K)), ∀ z,
        e₁ (actualFiniteProjectiveLine_framedModuleGroundDifference f M z) =
          actualTwoOpenSupportedDifference {p : Fin n × ℤ | 0 ≤ p.2}
            {p : Fin n × ℤ | p.2 ≤ 0} (actualFreeLaurentTransitionInCoefficients g) (e₀ z) := by
  let R := Polynomial K
  let L := LaurentPolynomial K
  let : Module K (C f M false) := chartGroundModule f M false
  let : Module K (C f M true) := chartGroundModule f M true
  let : Module K (D f M) := overlapGroundModule f M
  let : Module R (C f M false) := chartCoeffModule f M false
  let : Module R (C f M true) := chartCoeffModule f M true
  let : Module L (D f M) := overlapCoeffModule f M
  let : IsScalarTower K R (C f M false) := IsScalarTower.of_compHom K R _
  let : IsScalarTower K R (C f M true) := IsScalarTower.of_compHom K R _
  let : IsScalarTower K L (D f M) := IsScalarTower.of_compHom K L _
  obtain ⟨n, h⟩ := actualFiniteFlatProjectiveLine_framedModule_exists_chartBases f M W₀ F hCover
  let bP := (h true).some
  let eP := actualFiniteProjectiveLine_framedModule_localizedBasis f M true bP
  let bN := (h false).some
  let eN := actualFiniteProjectiveLine_framedModule_localizedBasis f M false bN
  let g := eN.repr.symm.trans eP.repr
  let U₁ : Set (Fin n × ℤ) := {p | 0 ≤ p.2}
  let V₁ : Set (Fin n × ℤ) := {p | p.2 ≤ 0}
  let E := Fin n × ℤ →₀ K
  let P₀ := Finsupp.supported K K U₁
  let Q₀ := Finsupp.supported K K V₁
  let cp : C f M true ≃ₗ[K] P₀ :=
    (bP.repr.restrictScalars K).trans (actualPolynomialLaurentChartCoordinates true)
  let cn : C f M false ≃ₗ[K] Q₀ :=
    (bN.repr.restrictScalars K).trans (actualPolynomialLaurentChartCoordinates false)
  let ec : D f M ≃ₗ[K] E :=
    (eP.repr.restrictScalars K).trans actualFreeLaurentCoefficients
  let es : (C f M false × C f M true) ≃ₗ[K] P₀ × Q₀ :=
    (LinearEquiv.prodComm K _ _).trans (cp.prodCongr cn)
  let ed := ec.trans (LinearEquiv.neg K)
  let g' := actualFreeLaurentTransitionInCoefficients g
  have hP (x : C f M true) : ec (groundRes f M true x) = cp x := by
    change actualFreeLaurentCoefficients (eP.repr (groundRes f M true x)) = _
    rw [show eP.repr (groundRes f M true x) =
        Finsupp.mapRange (lineLaurentPolynomial K true) (map_zero _) (bP.repr x) from by
      apply Finsupp.ext
      intro j
      rw [Finsupp.mapRange_apply]
      exact basis_repr_restrict f M true bP x j]
    exact (laurentEmbed_read_chart true (bP.repr x)).symm
  have hN (x : C f M false) : ec (groundRes f M false x) = g' (cn x) := by
    have h : eN.repr (groundRes f M false x) =
        Finsupp.mapRange (lineLaurentPolynomial K false) (map_zero _) (bN.repr x) := by
      apply Finsupp.ext
      intro j
      rw [Finsupp.mapRange_apply]
      exact basis_repr_restrict f M false bN x j
    change actualFreeLaurentCoefficients (eP.repr (groundRes f M false x)) =
      actualFreeLaurentCoefficients
        (g (actualFreeLaurentCoefficients.symm (cn x : E)))
    have hc : (cn x : E) = actualFreeLaurentCoefficients (eN.repr (groundRes f M false x)) :=
      (laurentEmbed_read_chart false (bN.repr x)).trans (congrArg _ h.symm)
    rw [hc, LinearEquiv.symm_apply_apply]
    simp [g]
  have hCompare (z : C f M false × C f M true) :
      ed (actualFiniteProjectiveLine_framedModuleGroundDifference f M z) =
        actualTwoOpenSupportedDifference U₁ V₁ g' (es z) := by
    change -ec (-(groundRes f M false z.1) + groundRes f M true z.2) =
      -(cp z.2 : E) + g' (cn z.1 : E)
    rw [map_add, map_neg, hN, hP]
    abel
  exact ⟨n, g, es, ed, hCompare⟩

set_option maxHeartbeats 2400000 in
-- The two authentic affine coefficient actions and the signs of the section maps are retained.
/-- The actual Čech difference of any framed line on a finite flat source
of the original projective line splits into a contractible identity and
finite projective remaining terms over the original field. -/
theorem actualFiniteFlatProjectiveLine_framedModule_finiteProjectiveDifference
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f]
    (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (W₀ : ι → X.Opens)
    (F : ∀ i, M.over (W₀ i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W₀ i)))
    (hCover : iSup W₀ = ⊤) :
    letI := chartGroundModule f M false
    letI := chartGroundModule f M true
    letI := overlapGroundModule f M
    ∃ (T P Q : ModuleCat.{0} K) (d : P →ₗ[K] Q)
      (e₀ : (C f M false × C f M true) ≃ₗ[K] T × P)
      (e₁ : D f M ≃ₗ[K] T × Q),
      Module.Finite K P ∧ Module.Projective K P ∧
      Module.Finite K Q ∧ Module.Projective K Q ∧ ∀ z,
        e₁ (actualFiniteProjectiveLine_framedModuleGroundDifference f M z) =
          (LinearMap.id.prodMap d) (e₀ z) := by
  let : Module K (C f M false) := chartGroundModule f M false
  let : Module K (C f M true) := chartGroundModule f M true
  let : Module K (D f M) := overlapGroundModule f M
  obtain ⟨n, g, es, ed, hCompare⟩ :=
    actualFiniteFlatProjectiveLine_framedModule_laurentDifference f M W₀ F hCover
  obtain ⟨N, P', Q', hP', hpP', hQ', hpQ', d, a, b, h⟩ :=
    actualFreeLaurentTwoOpenDifference_finiteProjectiveModel g
  let P₀ := Finsupp.supported K K {p : Fin n × ℤ | 0 ≤ p.2}
  let T := ModuleCat.of K (P₀ × Finsupp.supported K K N)
  refine ⟨T, ModuleCat.of K P', ModuleCat.of K Q', d, es.trans a, ed.trans b,
    hP', hpP', hQ', hpQ', fun z => ?_⟩
  change b (ed (actualFiniteProjectiveLine_framedModuleGroundDifference f M z)) =
    (LinearMap.id.prodMap d) (a (es z))
  rw [hCompare]
  exact h (es z)

end WP.AlgebraicGeometry.ProjectiveH1
