import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteDualOriginalEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentCanonicalChartRegularity
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedLocalizedBases

/-! A genuine Laurent-linear functional restricts to an original affine
chart dual exactly when each evaluation has the required regularity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial LaurentPolynomial TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f]

private abbrev U (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W := (lineOverlap K).opensRange
private abbrev A (i : Bool) := Γ(projectiveLine K, U (K := K) i)
private abbrev B (i : Bool) := Γ(X, f ⁻¹ᵁ U (K := K) i)
private abbrev C := Γ(projectiveLine K, W (K := K))
private abbrev T₀ := Γ(X, f ⁻¹ᵁ W (K := K))
private abbrev L := LaurentPolynomial K
private theorem hW (i : Bool) : W (K := K) ≤ U (K := K) i := by
  change (lineOverlap K).opensRange ≤ _
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev tgtRes (i : Bool) :=
  (projectiveLine K).presheaf.map (homOfLE (hW i)).op
private abbrev srcRes (i : Bool) :=
  X.presheaf.map (homOfLE (f.preimage_mono (hW i))).op
private abbrev eA (i : Bool) :=
  (affineImageSectionsIso (linePolynomialChart K i)).commRingCatIsoToRingEquiv
private abbrev eC (K : Type) [Field K] :=
  (affineImageSectionsIso (lineOverlap K)).commRingCatIsoToRingEquiv

local instance chartLatticeScalar (i : Bool) : Algebra (A (K := K) i) (B f i) :=
  (f.app (U (K := K) i)).hom.toAlgebra
local instance overlapLatticeScalar : Algebra (C (K := K)) (T₀ f) :=
  (f.app (W (K := K))).hom.toAlgebra
local instance overlapLaurentLatticeScalar : Algebra (L (K := K)) (T₀ f) :=
  (actualLineOverlapCoefficient f).toAlgebra
local instance chartLatticeDualAction (i : Bool) :
    Module (B f i) (Module.Dual (A (K := K) i) (B f i)) :=
  actualFiniteAlgebraDualModule
local instance overlapLatticeDualAction : Module (T₀ f) (Module.Dual (C (K := K)) (T₀ f)) :=
  actualFiniteAlgebraDualModule
local instance overlapLaurentLatticeDualAction : Module (T₀ f) (Module.Dual (L (K := K)) (T₀ f)) :=
  actualFiniteAlgebraDualModule

/-- The literal finite dual of the original overlap viewed over the
actual Laurent polynomial coefficient isomorphism. -/
def actualFiniteProjectiveLineLaurentCoefficientDualEquiv :
    Module.Dual (C (K := K)) (T₀ f) ≃ₗ[T₀ f] Module.Dual (L (K := K)) (T₀ f) :=
  actualFiniteAlgebraDualCoefficientEquiv (B := T₀ f) (eC K) (fun a => by
    change f.app (W (K := K)) a = f.app (W (K := K)) ((eC K).symm ((eC K) a))
    rw [RingEquiv.symm_apply_apply])

/-- The original affine chart dual embedded into literal overlap functionals. -/
def actualFiniteProjectiveLineChartDualLaurentRestriction (i : Bool)
    (l : Module.Dual (A (K := K) i) (B f i)) : Module.Dual (L (K := K)) (T₀ f) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  exact actualFiniteProjectiveLineLaurentCoefficientDualEquiv f
    (actualFiniteProjectiveLineDualOverlapEquiv f i ((1 : T₀ f) ⊗ₜ[B f i] l))

private theorem tgtRes_read (i : Bool) (a : A (K := K) i) :
    eC K (tgtRes i a) = lineLaurentPolynomial K i (eA i a) :=
  ConcreteCategory.congr_hom (lineOverlap_sections K i (hW i)) a

/-- The genuine Laurent restriction evaluates on the literal chart
source as the corresponding original polynomial coefficient. -/
theorem actualFiniteProjectiveLineChartDualLaurentRestriction_apply (i : Bool)
    (l : Module.Dual (A (K := K) i) (B f i)) (b : B f i) :
    actualFiniteProjectiveLineChartDualLaurentRestriction f i l (srcRes f i b) =
      lineLaurentPolynomial K i (eA i (l b)) := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  change eC K (actualFiniteProjectiveLineDualOverlapEquiv f i
    ((1 : T₀ f) ⊗ₜ[B f i] l) (srcRes f i b)) = _
  rw [actualFiniteProjectiveLineDualOverlapEquiv_evaluate_original, tgtRes_read]

private theorem polynomialLaurent_injective (i : Bool) :
    Function.Injective (lineLaurentPolynomial K i) := by
  cases i
  · rw [lineLaurent_negative, lineLaurent_positive]
    exact (LaurentPolynomial.invert (R := K)).injective.comp Polynomial.toLaurent_injective
  · rw [lineLaurent_positive]
    exact Polynomial.toLaurent_injective

/-- The embedded original finite chart dual is faithfully read on the
literal source functions of that chart. -/
theorem actualFiniteProjectiveLineChartDualLaurentRestriction_injective (i : Bool) :
    Function.Injective (actualFiniteProjectiveLineChartDualLaurentRestriction f i) := by
  intro a b h
  apply LinearMap.ext
  intro x
  apply (eA (K := K) i).injective
  apply polynomialLaurent_injective i
  have hx := DFunLike.congr_fun h (srcRes f i x)
  rwa [actualFiniteProjectiveLineChartDualLaurentRestriction_apply,
    actualFiniteProjectiveLineChartDualLaurentRestriction_apply] at hx

omit [IsFinite f] [Flat f] in
private theorem chartScalar_restrict (i : Bool) (a : A (K := K) i) (b : B f i) :
    srcRes f i (a • b) = lineLaurentPolynomial K i (eA i a) • srcRes f i b := by
  change srcRes f i (f.app (U (K := K) i) a * b) =
    actualLineOverlapCoefficient f (lineLaurentPolynomial K i (eA i a)) * srcRes f i b
  rw [map_mul, ← tgtRes_read]
  have h := (ConcreteCategory.congr_hom (f.naturality (homOfLE (hW i)).op) a).symm
  change srcRes f i (f.app (U (K := K) i) a) = f.app (W (K := K)) (tgtRes i a) at h
  rw [h]
  change f.app (W (K := K)) (tgtRes i a) * srcRes f i b =
    f.app (W (K := K)) ((eC K).symm (eC K (tgtRes i a))) * srcRes f i b
  rw [RingEquiv.symm_apply_apply]

omit [IsFinite f] [Flat f] in
private theorem chartCoordinate_restrict (i : Bool) :
    srcRes f i (actualLineChartCoefficient f i Polynomial.X) =
      actualLineOverlapCoefficient f (T (if i then 1 else -1)) := by
  let a := (eA (K := K) i).symm (Polynomial.X : K[X])
  have h := (ConcreteCategory.congr_hom (f.naturality (homOfLE (hW i)).op) a).symm
  change srcRes f i (f.app (U (K := K) i) a) = f.app (W (K := K)) (tgtRes i a) at h
  have ht := tgtRes_read i a
  change eC K (tgtRes i a) = lineLaurentPolynomial K i ((eA i) ((eA i).symm Polynomial.X)) at ht
  rw [RingEquiv.apply_symm_apply] at ht
  have ha : lineLaurentPolynomial K i (Polynomial.X : K[X]) = T (if i then 1 else -1) := by
    cases i
    · rw [lineLaurent_negative, RingHom.comp_apply, lineLaurent_positive]
      simp
    · rw [lineLaurent_positive]
      simp
  rw [ha] at ht
  have h' : tgtRes i a = (eC K).symm (T (if i then 1 else -1)) :=
    (eC K).injective (ht.trans ((eC K).apply_symm_apply _).symm)
  rw [h'] at h
  exact h

omit [Flat f] in
private theorem functional_determine (i : Bool)
    (a b : Module.Dual (L (K := K)) (T₀ f))
    (h : ∀ x : B f i, a (srcRes f i x) = b (srcRes f i x)) :
    a = b := by
  let c := actualLineChartCoefficient f i Polynomial.X
  have hc : X.basicOpen c = f ⁻¹ᵁ W (K := K) := by
    change X.basicOpen (f.app (U (K := K) i) (linePositivePowerChartCoordinate K i)) = _
    rw [← Scheme.preimage_basicOpen]
    rw [show (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K i) = W (K := K) by
      simpa using linePositivePowerChartCoordinate_basicOpen K i Nat.zero_lt_one]
  let hU := (isAffineOpen_opensRange (linePolynomialChart K i)).preimage f
  let : Algebra (B f i) (T₀ f) := (srcRes f i).hom.toAlgebra
  let : IsLocalization.Away c (T₀ f) :=
    hU.isLocalization_of_eq_basicOpen c (homOfLE (f.preimage_mono (hW i))) hc.symm
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x, u⟩, hx⟩ := IsLocalization.surj (Submonoid.powers c) z
  obtain ⟨n, hn⟩ := u.property
  change z * srcRes f i u.val = srcRes f i x at hx
  have hT := chartCoordinate_restrict f i
  change srcRes f i c = actualLineOverlapCoefficient f (T (if i then 1 else -1)) at hT
  rw [← hn, map_pow, hT, ← map_pow, mul_comm] at hx
  let t : L (K := K) := T (if i then 1 else -1) ^ n
  have ht : IsUnit t := (LaurentPolynomial.isUnit_T _).pow n
  change t • z = srcRes f i x at hx
  have he := h x
  rw [← hx, map_smul, map_smul] at he
  exact (ht.smul_left_cancel).mp he

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1600000 in
-- Divide each genuine chart evaluation through its exact injective Laurent coefficient map.
/-- A genuine Laurent-linear functional comes from the actual chart
dual exactly when its values on the literally restricted source
functions lie in the original polynomial chart coefficient image. -/
theorem actualFiniteProjectiveLineChartDualLaurentRestriction_mem_range_iff
    (i : Bool) (l : Module.Dual (L (K := K)) (T₀ f)) :
    l ∈ Set.range (actualFiniteProjectiveLineChartDualLaurentRestriction f i) ↔
    ∀ b : B f i, l (srcRes f i b) ∈ Set.range (lineLaurentPolynomial K i) := by
  constructor
  · rintro ⟨m, rfl⟩ b
    rw [actualFiniteProjectiveLineChartDualLaurentRestriction_apply]
    exact ⟨eA i (m b), rfl⟩
  · intro h
    let ψ := (lineLaurentPolynomial K i).comp (eA i).toRingHom
    have hi : Function.Injective ψ := (polynomialLaurent_injective i).comp (eA i).injective
    have he (b : B f i) : ∃ a : A (K := K) i, ψ a = l (srcRes f i b) := by
      obtain ⟨p, hp⟩ := h b
      refine ⟨(eA i).symm p, ?_⟩
      change lineLaurentPolynomial K i ((eA i) ((eA i).symm p)) = _
      rwa [RingEquiv.apply_symm_apply]
    let m (b : B f i) := (he b).choose
    have hm (b : B f i) : ψ (m b) = l (srcRes f i b) := (he b).choose_spec
    let m' : Module.Dual (A (K := K) i) (B f i) :=
      { toFun := m
        map_add' b c := by
          apply hi
          rw [map_add, hm, hm, hm, map_add, map_add]
        map_smul' a b := by
          apply hi
          change ψ (m (a • b)) = ψ (a * m b)
          rw [map_mul, hm, hm, chartScalar_restrict, map_smul, smul_eq_mul]
          rfl }
    refine ⟨m', functional_determine f i _ _ ?_⟩
    intro b
    rw [actualFiniteProjectiveLineChartDualLaurentRestriction_apply]
    exact hm b

end WP.AlgebraicGeometry.ProjectiveH1
