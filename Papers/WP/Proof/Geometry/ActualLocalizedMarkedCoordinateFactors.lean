import Papers.WP.Proof.Geometry.ActualGlobalConormalBaseChangeIso
import Mathlib.RingTheory.Spectrum.Prime.Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.RelativeP1
namespace WP.Geometry.MarkedCoordinateFactors
variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)
variable {S : Type} [CommRing S] (φ : R →+* S)

/-- A whole affine test scheme on the original relative chart, with its fixed coefficient map. -/
def probe (b : Bool) (r : S) : Spec (CommRingCat.of S) ⟶ RelativeP1.Line K R ρ :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom φ r)) ≫ RelativeP1.polynomialChart K R ρ b

@[reassoc] theorem probe_ground (b : Bool) (r : S) :
    probe K R ρ φ b r ≫ RelativeP1.toBase K R ρ = Spec.map (CommRingCat.ofHom φ) := by
  rw [probe, Category.assoc, RelativeP1.polynomialChart_ground, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun _ => Polynomial.eval₂_C _ _)

@[reassoc] theorem probe_original (b : Bool) (r : S) :
    probe K R ρ φ b r ≫ RelativeP1.toLine K R ρ =
      Spec.map (CommRingCat.ofHom (eval₂RingHom (φ.comp (ρ.comp C)) r)) ≫
        NonzeroProjectiveLine.linePolynomialChart K b := by
  rw [probe, Category.assoc, RelativeP1.polynomialChart_original,
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp [RelativeP1.coefficientMap]
  · simp

@[reassoc] theorem probe_precompose {L : Type} [CommRing L] (ψ : S →+* L)
    (b : Bool) (r : S) :
    Spec.map (CommRingCat.ofHom ψ) ≫ probe K R ρ φ b r =
      probe K R ρ (ψ.comp φ) b (ψ r) := by
  rw [probe, probe, ← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro c
    simp
  · simp

/-- Laurent overlap evaluated at an actual unit, retaining the entire Spec S map. -/
theorem probe_overlap (u : Sˣ) :
    probe K R ρ φ true (u⁻¹ : Sˣ) = probe K R ρ φ false (u : S) := by
  let e : LaurentPolynomial R →+* S := LaurentPolynomial.eval₂ φ u⁻¹
  have he (b : Bool) : e.comp (RelativeP1.overlapRingMap R b) =
      eval₂RingHom φ (if b then (u⁻¹ : Sˣ) else (u : S)) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      simp [e]
    · cases b <;> simp [e, LaurentPolynomial.eval₂_T]
  have h := congrArg (fun f => Spec.map (CommRingCat.ofHom e) ≫ f)
    (RelativeP1.overlap_square K R ρ)
  simpa only [probe, ← Category.assoc, RelativeP1.overlapMorphism, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, he, Bool.false_eq_true, ite_false, ite_true] using h.symm

theorem probe_scaled_overlap (a : Rˣ) (u : Sˣ) :
    probe K R ρ φ false (φ (a : R) * (u : S)) =
      probe K R ρ φ true (φ (a⁻¹ : Rˣ) * (u⁻¹ : Sˣ)) := by
  let v : Sˣ := Units.map φ.toMonoidHom a
  have hv : (v : S) = φ (a : R) := rfl
  have hv' : (v⁻¹ : Sˣ).val = φ (a⁻¹ : Rˣ) := by
    change (↑((Units.map φ.toMonoidHom) a)⁻¹ : S) = _
    rw [← map_inv]
    rfl
  have h := probe_overlap K R ρ φ (v * u)
  simp only [mul_inv_rev, Units.val_mul, hv, hv'] at h
  rw [mul_comm (u⁻¹ : Sˣ).val] at h
  exact h.symm

@[reassoc] theorem probe_reflection (r : S) :
    probe K R ρ φ false r ≫ (P1AffineSymmetries.relativeReflectionIso K R ρ).hom =
      probe K R ρ φ false (1 - r) := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ RelativeP1.toLine K R ρ = _ ≫ RelativeP1.toLine K R ρ
    rw [Category.assoc, P1AffineSymmetries.relativeReflection_original,
      probe_original_assoc, probe_original]
    change Spec.map _ ≫ (ProjectiveNodeComponents.lineChartEmbedding K ≫
      P1AffineSymmetries.reflection K) = _
    rw [P1AffineSymmetries.primary_reflection, ← Category.assoc, ← Spec.map_comp]
    congr 1
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change eval₂ _ r (P1AffineSymmetries.polynomialReflection K (C c)) = _
      have hc : P1AffineSymmetries.polynomialReflection K (C c) = C c :=
        (P1AffineSymmetries.polynomialReflection K).commutes c
      rw [hc]
      simp
    · change eval₂ _ r (P1AffineSymmetries.polynomialReflection K X) = _
      simp [P1AffineSymmetries.polynomialReflection]
  · change (_ ≫ _) ≫ RelativeP1.toBase K R ρ = _ ≫ RelativeP1.toBase K R ρ
    rw [Category.assoc, P1AffineSymmetries.relativeReflection_ground,
      probe_ground, probe_ground]

/-- Reflection in the infinity chart wherever BOTH coordinates are units. -/
theorem probe_reflection_infinity_units (u v : Sˣ) (hv : (v : S) = (u : S) - 1) :
    probe K R ρ φ true (u : S) ≫ (P1AffineSymmetries.relativeReflectionIso K R ρ).hom =
      probe K R ρ φ true ((u : S) * (v⁻¹ : Sˣ)) := by
  have h := probe_overlap K R ρ φ u⁻¹
  simp only [inv_inv] at h
  rw [h, probe_reflection]
  have hs : (v : S) * (u⁻¹ : Sˣ) = 1 - (u⁻¹ : Sˣ) := by
    rw [hv, sub_mul, Units.mul_inv, one_mul]
  rw [← hs, ← Units.val_mul, ← probe_overlap]
  congr 1

/-- The formula extends over the full infinity-section neighborhood, including x = 0. -/
theorem probe_reflection_infinity [IsDomain S] (r : S) (hr : r ≠ 0)
    (v : Sˣ) (hv : (v : S) = r - 1) :
    probe K R ρ φ true r ≫ (P1AffineSymmetries.relativeReflectionIso K R ρ).hom =
      probe K R ρ φ true (r * (v⁻¹ : Sˣ)) := by
  let L := Localization.Away r
  let ψ : S →+* L := algebraMap S L
  have hinj : Function.Injective ψ :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  have hd : IsDominant (Spec.map (CommRingCat.ofHom ψ)) := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap ψ)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot ψ).mp hinj]
    exact bot_le
  let := hd
  let : IsProper (NonzeroProjectiveLine.lineStructureMorphism K) :=
    ProjectiveLineRigidity.lineStructure_proper K
  let : IsSeparated (RelativeP1.toBase K R ρ) := by
    dsimp only [RelativeP1.toBase]
    infer_instance
  refine ext_of_isDominant_of_isSeparated (RelativeP1.toBase K R ρ)
    (by rw [Category.assoc, P1AffineSymmetries.relativeReflection_ground,
      probe_ground, probe_ground]) (Spec.map (CommRingCat.ofHom ψ)) ?_
  rw [← Category.assoc, probe_precompose, probe_precompose]
  let hu := IsLocalization.map_units L (⟨r, Submonoid.mem_powers r⟩ : Submonoid.powers r)
  let u : Lˣ := hu.unit
  let w : Lˣ := Units.map ψ.toMonoidHom v
  have hu' : (u : L) = ψ r := hu.unit_spec
  have hw : (w : L) = (u : L) - 1 := by
    change ψ (v : S) = _
    rw [hv, map_sub, map_one, hu']
  have h := probe_reflection_infinity_units K R ρ (ψ.comp φ) u w hw
  have hw' : (w⁻¹ : Lˣ).val = ψ (v⁻¹ : Sˣ) := by
    change (↑((Units.map ψ.toMonoidHom) v)⁻¹ : L) = _
    rw [← map_inv]
    rfl
  rw [hu', hw'] at h
  simpa only [map_mul] using h

@[reassoc] theorem probe_scaling (c : Rˣ) (b : Bool) (r : S) :
    probe K R ρ φ b r ≫ (P1AffineSymmetries.relativeScalingIso K R ρ c).hom =
      probe K R ρ φ b ((if b then φ (c⁻¹ : Rˣ) else φ (c : R)) * r) := by
  change (Spec.map _ ≫ RelativeP1.polynomialChart K R ρ b) ≫
    P1AffineSymmetries.scaling K R ρ c = _
  rw [Category.assoc, P1AffineSymmetries.polynomialChart_scaling, ← Category.assoc]
  congr 1
  cases b
  all_goals
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      change eval₂ φ r (UnitConicP1.scale R _ (C a)) = _
      rw [(show UnitConicP1.scale R _ (C a) = C a from
        (UnitConicP1.scale R _).commutes a)]
      simp
    · simp [UnitConicP1.scale_X, UnitConicP1.scale_symm_X]

@[reassoc] theorem evaluation_scale (c : Rˣ) (r : S) :
    Spec.map (CommRingCat.ofHom (eval₂RingHom φ r)) ≫ (UnitConicP1.scaleIso R c).hom =
      Spec.map (CommRingCat.ofHom (eval₂RingHom φ (φ (c : R) * r))) := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change eval₂ φ r (UnitConicP1.scale R c (C a)) = _
    have ha : UnitConicP1.scale R c (C a) = C a := (UnitConicP1.scale R c).commutes a
    rw [ha]
    simp
  · simp [UnitConicP1.scale_X]

theorem reflection_twice : (P1AffineSymmetries.relativeReflectionIso K R ρ).hom ≫
    (P1AffineSymmetries.relativeReflectionIso K R ρ).hom = 𝟙 _ := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ RelativeP1.toLine K R ρ = (𝟙 _) ≫ RelativeP1.toLine K R ρ
    simp only [Category.assoc, P1AffineSymmetries.relativeReflection_original,
      P1AffineSymmetries.relativeReflection_original_assoc,
      P1AffineSymmetries.reflection_twice, Category.comp_id, Category.id_comp]
  · change (_ ≫ _) ≫ RelativeP1.toBase K R ρ = (𝟙 _) ≫ RelativeP1.toBase K R ρ
    simp only [Category.assoc, P1AffineSymmetries.relativeReflection_ground, Category.id_comp]

end WP.Geometry.MarkedCoordinateFactors

namespace WP.Geometry.ActualMarkedCoordinates
open MarkedCoordinateFactors SmoothParameterChanges
open WP.AlgebraicGeometry.UniversalSmoothing
variable (K : Type) [Field K]
abbrev B := BaseRing K
variable {S : Type} [CommRing S] (φ : B K →+* S)

def curveChart (i : Fin 3) (b : Bool) : Spec (CommRingCat.of (Polynomial (B K))) ⟶ Curve K i :=
  BaseChange.polynomialChart K (B K) (specialization K i) b ≫ (originalFibreIso K i).inv

/-- The original conic chart tested by an ENTIRE affine scheme, not just field points. -/
def conicProbe (i : Fin 3) (b : Bool) (r : S) : Spec (CommRingCat.of S) ⟶ Curve K i :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom φ r)) ≫ curveChart K i b

abbrev commonProbe := probe K (B K) (SmoothBaseP1.parameterMap K) φ

theorem parameterUnit_coe (i : Fin 3) : (parameterUnit K i : B K) = parameterValue K i :=
  (parameterValue_isUnit K i).unit_spec

@[reassoc] theorem polynomialChart_lineIso (i : Fin 3) (b : Bool) :
    RelativeP1.polynomialChart K (B K) (specialization K i) b ≫ (lineIso K i).hom =
      RelativeP1.polynomialChart K (B K) (SmoothBaseP1.parameterMap K) b := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ RelativeP1.toLine K (B K) (SmoothBaseP1.parameterMap K) =
      RelativeP1.polynomialChart K (B K) (SmoothBaseP1.parameterMap K) b ≫
        RelativeP1.toLine K (B K) (SmoothBaseP1.parameterMap K)
    rw [Category.assoc, lineIso_original, RelativeP1.polynomialChart_original,
      RelativeP1.polynomialChart_original]
    simp only [RelativeP1.coefficientMap, specialization_coefficients]
    rfl
  · change (_ ≫ _) ≫ RelativeP1.toBase K (B K) (SmoothBaseP1.parameterMap K) =
      RelativeP1.polynomialChart K (B K) (SmoothBaseP1.parameterMap K) b ≫
        RelativeP1.toBase K (B K) (SmoothBaseP1.parameterMap K)
    rw [Category.assoc, lineIso_ground, RelativeP1.polynomialChart_ground,
      RelativeP1.polynomialChart_ground]

@[reassoc] theorem conicProbe_normalization (i : Fin 3) (b : Bool) (r : S) :
    conicProbe K φ i b r ≫ (normalization K i).hom =
      (if b then commonProbe K φ false (φ (parameterValue K i) * r)
        else commonProbe K φ true r) ≫ (targetSymmetry K i).hom := by
  have hc : curveChart K i b ≫ (normalization K i).hom =
      UnitConicP1.conicLocal K (B K) (specialization K i) (parameterUnit K i) b ≫
        (lineIso K i).hom ≫ (targetSymmetry K i).hom := by
    simp only [curveChart, normalization, Iso.trans_hom, Category.assoc]
    exact chart_rawTrivialization_assoc K i b (targetSymmetry K i).hom
  rw [conicProbe, Category.assoc, hc]
  cases b
  · simp only [UnitConicP1.conicLocal, Bool.false_eq_true, ite_false]
    rw [polynomialChart_lineIso_assoc]
    rfl
  · simp only [UnitConicP1.conicLocal, ite_true, Category.assoc]
    rw [polynomialChart_lineIso_assoc, evaluation_scale_assoc, parameterUnit_coe]
    rfl

@[reassoc] theorem zero_normalization (b : Bool) (r : S) :
    conicProbe K φ 0 b r ≫ (normalization K 0).hom =
      if b then commonProbe K φ false (φ (SmoothBaseP1.parameter K) * r)
        else commonProbe K φ true r := by
  rw [conicProbe_normalization]
  exact Category.comp_id _

@[reassoc] theorem reciprocal_normalization (b : Bool) (r : S) :
    conicProbe K φ 1 b r ≫ (normalization K 1).hom =
      if b then commonProbe K φ false r else
        commonProbe K φ true (φ ((SmoothBaseP1.parameterUnit K)⁻¹ : (B K)ˣ) * r) := by
  rw [conicProbe_normalization]
  cases b
  · exact probe_scaling K (B K) (SmoothBaseP1.parameterMap K) φ
      (SmoothBaseP1.parameterUnit K) true r
  · change commonProbe K φ false (φ ((SmoothBaseP1.parameterUnit K)⁻¹ : (B K)ˣ) * r) ≫
      (P1AffineSymmetries.relativeScalingIso K (B K) (SmoothBaseP1.parameterMap K)
        (SmoothBaseP1.parameterUnit K)).hom = _
    rw [probe_scaling]
    congr 1
    simp only [Bool.false_eq_true, ite_false]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

@[reassoc] theorem reflected_finite_normalization (r : S) :
    conicProbe K φ 2 true r ≫ (normalization K 2).hom =
      commonProbe K φ false (1 - φ (1 - SmoothBaseP1.parameter K) * r) := by
  rw [conicProbe_normalization]
  exact probe_reflection K (B K) (SmoothBaseP1.parameterMap K) φ _

@[reassoc] theorem reflected_infinite_normalization (r : S) :
    conicProbe K φ 2 false r ≫ (normalization K 2).hom =
      commonProbe K φ true r ≫ (P1AffineSymmetries.relativeReflectionIso K (B K)
        (SmoothBaseP1.parameterMap K)).hom := by
  rw [conicProbe_normalization]
  rfl

end WP.Geometry.ActualMarkedCoordinates
