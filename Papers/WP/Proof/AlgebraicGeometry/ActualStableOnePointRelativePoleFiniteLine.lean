import Papers.WP.Proof.AlgebraicGeometry.ActualCartesianSectionComplements
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveProperMap
import Papers.WP.Proof.AlgebraicGeometry.ActualProperRelativeFiniteClosedFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeReciprocalPolePencil
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNoetherianAugmentedPoleCech
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRelativeOriginalMarkedPoleChart

/-! A genuine finite relative line and affine marked complement for the original stable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.RelativeP1 WP.Geometry.Prestable WP.AlgebraicGeometry
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R]
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev σ := F.prestable.marks (0 : Fin 1)

/-- The original relative line over a rational coefficient algebra uses the zero evaluation. -/
abbrev actualStableOnePointRelativeLineParameter (R : Type) [CommRing R] [Algebra ℚ R] :=
  (algebraMap ℚ R).comp (Polynomial.evalRingHom (0 : ℚ))

private theorem dimensionOne_exists_other {Z : Scheme.{0}} (hDim : topologicalKrullDim Z = 1)
    (x : Z) :
    ∃ y : Z, y ≠ x := by
  by_contra! h
  let : Subsingleton ↥Z := ⟨fun a b => (h a).trans (h b).symm⟩
  have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥Z
  rw [hDim] at h₀
  norm_num at h₀

set_option maxHeartbeats 1800000 in
-- The finite and infinite charts are already separated on the literal geometric closed fibre.
/-- A proper relative map whose original affine target open pulls back to the
original marked complement is finite on the whole local base. -/
theorem actualStableOnePoint_relativeMap_isFinite_of_markedComplement
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated p]
    (f : X F ⟶ Y) (hf : f ≫ p = q F) (U : Y.Opens)
    (hU : (f ⁻¹ᵁ U : Set (X F)) = (Set.range (σ F))ᶜ) : IsFinite f := by
  let κ := IsLocalRing.ResidueField R
  let K := AlgebraicClosure κ
  let : Algebra R K := ((algebraMap κ K).comp (algebraMap R κ)).toAlgebra
  let : CharZero K := charZero_of_injective_ringHom
    ((algebraMap κ K).comp ((algebraMap R κ).comp (algebraMap ℚ R))).injective
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let z := IsLocalRing.closedPoint K
  have hz : b z = IsLocalRing.closedPoint R := by
    apply PrimeSpectrum.ext
    change (IsLocalRing.maximalIdeal K).comap (algebraMap R K) = IsLocalRing.maximalIdeal R
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
    change RingHom.ker ((algebraMap κ K).comp (algebraMap R κ)) = IsLocalRing.maximalIdeal R
    rw [RingHom.ker_comp_of_injective _ (algebraMap κ K).injective,
      IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]
  let : IsProper (f ≫ p) := hf.symm ▸ F.prestable.proper
  let : IsProper f := IsProper.of_comp f p
  apply actualProperRelativeMap_isFinite_of_localClosedFibreBaseChange f p b z hz
  let E := actualBaseChangedRelativeMap f p b
  let H := isPullback_actualBaseChangedRelativeMap f p b
  let : IsProper E := MorphismProperty.of_isPullback (P := @IsProper) H.flip inferInstance
  let : IsIntegral (pullback (f ≫ p) b) := by
    rw [hf]
    exact actualStableOnePointField_isIntegral (cartesianStableFamily F b)
  let : IsLocallyNoetherian (pullback (f ≫ p) b) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (f ≫ p) b)
  let : CompactSpace ↥(pullback (f ≫ p) b) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (f ≫ p) b)
  let : IsNoetherian (pullback (f ≫ p) b) := ⟨⟩
  have hDim : topologicalKrullDim ↥(pullback (f ≫ p) b) = 1 := by
    rw [hf]
    exact (F.prestable.geometricFibres K b).dimension
  have hSides (v : X F ⟶ Spec (CommRingCat.of R)) (hv : v = q F) :
      (∃ x : ↥(pullback v b), pullback.fst v b x ∈ f ⁻¹ᵁ U) ∧
        (∃ x : ↥(pullback v b), pullback.fst v b x ∉ f ⁻¹ᵁ U) := by
    subst v
    let G := cartesianStableFamily F b
    let τ := G.prestable.marks (0 : Fin 1)
    have hRange : Set.range τ = (pullback.fst (q F) b) ⁻¹' Set.range (σ F) :=
      actualCartesianMark_range (q F) b F.prestable.marks F.prestable.section_eq 0
    have hd := (F.prestable.geometricFibres K b).dimension
    obtain ⟨x, hx⟩ := dimensionOne_exists_other hd (τ z)
    have hOut : x ∉ Set.range τ := by
      rintro ⟨y, hy⟩
      exact hx (hy.symm.trans (congrArg τ (Subsingleton.elim y z)))
    constructor
    · refine ⟨x, ?_⟩
      change pullback.fst (q F) b x ∈ (f ⁻¹ᵁ U : Set (X F))
      rw [hU]
      exact fun hx' => hOut (hRange.symm ▸
        (show x ∈ (pullback.fst (q F) b) ⁻¹' Set.range (σ F) from hx'))
    · refine ⟨τ z, ?_⟩
      change pullback.fst (q F) b (τ z) ∉ (f ⁻¹ᵁ U : Set (X F))
      rw [hU]
      intro h
      apply h
      change τ z ∈ (pullback.fst (q F) b) ⁻¹' Set.range (σ F)
      rw [← hRange]
      exact Set.mem_range_self z
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hSides (f ≫ p) hf
  have hNe : E x ≠ E y := by
    intro h
    apply hy
    change f (pullback.fst (f ≫ p) b y) ∈ U
    change f (pullback.fst (f ≫ p) b x) ∈ U at hx
    have hChart (v : ↥(pullback (f ≫ p) b)) :
        pullback.fst p b (E v) = f (pullback.fst (f ≫ p) b v) :=
      congrArg (fun g : pullback (f ≫ p) b ⟶ Y => g v) (actualBaseChangedRelativeMap_fst f p b)
    rw [← hChart y, ← h, hChart x]
    exact hx
  exact actualIntegralCurve_properNonconstant_isFinite E hDim.le hNe

variable [IsNoetherianRing R]

set_option maxHeartbeats 2100000 in
-- The actual second-order function gives reciprocal coordinates on the original pair.
/-- The original stable one-pointed curve has a finite relative line obtained
from its actual double pole. Its finite chart is the original affine marked complement. -/
theorem exists_actualStableOnePoint_noetherianFiniteLineWithAffineMarkedComplement :
    ∃ (U : (X F).affineOpens) (V : (X F).Opens) (t : Γ(X F, U.val)),
      (V : Set (X F)) = (Set.range (σ F))ᶜ ∧ U.val ⊔ V = ⊤ ∧
      (X F).basicOpen t = U.val ⊓ V ∧ t ∈ nonZeroDivisorsRight Γ(X F, U.val) ∧
      IsAffineOpen V ∧
      ∃ (a : Γ(X F, U.val)) (x : Γ(X F, V)), ActualPrincipalPoleEquation U.val V t 2 a x ∧
      let ρ := actualStableOnePointRelativeLineParameter R
      ∃ e : X F ⟶ Line ℚ R ρ, e ≫ toBase ℚ R ρ = q F ∧ IsFinite e ∧
        e ⁻¹ᵁ (polynomialChart ℚ R ρ true).opensRange = V := by
  let : IsProper (q F) := F.prestable.proper
  let : IsLocallyNoetherian (X F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let : CompactSpace ↥(X F) := QuasiCompact.compactSpace_of_compactSpace (q F)
  let : IsNoetherian (X F) := ⟨⟩
  obtain ⟨U, V, t, ε, hV, hCov, hBasic, hReg, -, hs, hε, hKer⟩ :=
    exists_actualStableRelativeOriginalMarkedPoleChart F 0
  have hε' : ε = actualMarkedOpenEvaluation (σ F) U.val hs.ge := hε
  have hKer' : RingHom.ker (actualMarkedOpenEvaluation (σ F) U.val hs.ge) = Ideal.span {t} :=
    hε' ▸ hKer
  obtain ⟨a, x, hx⟩ := exists_actualStableOnePoint_originalNoetherianHigherPole
    F U.property hCov hV hs.ge t hBasic hKer' 0
  obtain ⟨y, hC, ⟨w, hy⟩, hInv⟩ :=
    exists_actualReciprocalPositivePoleCharts U.val V hCov t hBasic 2 a x hx
  let B := (X F).basicOpen (1 + t * a)
  let hBU : B ≤ U.val := (X F).basicOpen_le _
  have hB : (X F).basicOpen y = B ⊓ V := by
    rw [hy, (X F).basicOpen_mul, (X F).basicOpen_of_isUnit w.isUnit,
      (X F).basicOpen_pow _ (by decide : 0 < (2 : ℕ)), Scheme.basicOpen_res, hBasic,
      ← inf_assoc, inf_eq_left.mpr hBU, inf_eq_left.mpr inf_le_left]
  let ρ := actualStableOnePointRelativeLineParameter R
  obtain ⟨e, he, hW, _, _⟩ := exists_actualRelativeReciprocalPolePencil ℚ ρ (q F)
    B V y x hC hB hInv
  let W := (polynomialChart ℚ R ρ true).opensRange
  let : IsProper (lineStructureMorphism ℚ) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper ℚ
  let : IsSeparated (toBase ℚ R ρ) := by
    change IsSeparated (pullback.snd (lineStructureMorphism ℚ) (basePoint ℚ R ρ))
    infer_instance
  let : IsFinite e := actualStableOnePoint_relativeMap_isFinite_of_markedComplement
    F (toBase ℚ R ρ) e he W (by rw [show e ⁻¹ᵁ W = V from hW, hV])
  have hAff : IsAffineOpen V := by
    rw [← hW]
    exact (isAffineOpen_opensRange (polynomialChart ℚ R ρ true)).preimage e
  exact ⟨U, V, t, hV, hCov, hBasic, hReg, hAff, a, x, hx, e, he, inferInstance, hW⟩

end WP.AlgebraicGeometry.MarkedCurves
