import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalFiniteDualPairs
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteLaurentDualChartLattices
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineOverlapGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineGenuineLaurentDual

/-! The global original canonical sections are exactly the regular
Laurent dual of the original structural module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial TensorProduct
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ projectiveLine K)
  [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)

private abbrev targetChart (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev targetOverlap := (lineOverlap K).opensRange
private abbrev sourceChart (i : Bool) := f ⁻¹ᵁ targetChart (K := K) i
private abbrev sourceOverlap := f ⁻¹ᵁ targetOverlap (K := K)
private abbrev chartCoeff (i : Bool) := Γ(projectiveLine K, targetChart (K := K) i)
private abbrev overlapCoeff := Γ(projectiveLine K, targetOverlap (K := K))
private abbrev chartRing (i : Bool) := Γ(X, sourceChart f i)
private abbrev overlapRing := Γ(X, sourceOverlap f)
private abbrev q := f ≫ lineStructureMorphism K
private abbrev L := LaurentPolynomial K
private abbrev unitModule := SheafOfModules.unit X.ringCatSheaf

local instance globalLaurentChartRingAction (i : Bool) :
    Algebra (chartCoeff (K := K) i) (chartRing f i) :=
  (f.app (targetChart (K := K) i)).hom.toAlgebra
local instance globalLaurentOverlapRingAction : Algebra (overlapCoeff (K := K)) (overlapRing f) :=
  (f.app (targetOverlap (K := K))).hom.toAlgebra
local instance globalLaurentPolynomialRingAction : Algebra (L (K := K)) (overlapRing f) :=
  (actualLineOverlapCoefficient f).toAlgebra

private abbrev chartDual (i : Bool) := Module.Dual (chartCoeff (K := K) i) (chartRing f i)
private abbrev overlapDual := Module.Dual (overlapCoeff (K := K)) (overlapRing f)
private abbrev laurentDual := Module.Dual (L (K := K)) (overlapRing f)
private abbrev α := -(T (-2) : L (K := K))
private abbrev γ := -(T 2 : L (K := K))

local instance globalLaurentChartDual (i : Bool) : Module (chartRing f i) (chartDual f i) :=
  actualFiniteAlgebraDualModule
local instance globalLaurentOverlapDual : Module (overlapRing f) (overlapDual f) :=
  actualFiniteAlgebraDualModule
local instance globalLaurentPolynomialDual : Module (overlapRing f) (laurentDual f) :=
  actualFiniteAlgebraDualModule

local instance globalLaurentChartGround (i : Bool) : Module K (chartDual f i) :=
  Module.compHom _ (affineGroundConstants (q f) (sourceChart f i)).hom
local instance globalLaurentOverlapGround : Module K (overlapDual f) :=
  Module.compHom _ (affineGroundConstants (q f) (sourceOverlap f)).hom

omit [CharZero K] in
private theorem α_mul_γ : (α (K := K)) * γ = 1 := by
  rw [neg_mul_neg, ← T_add]
  exact T_zero

omit [CharZero K] in
private theorem γ_mul_α : (γ (K := K)) * α = 1 := by
  rw [mul_comm, α_mul_γ]

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem scale_agrees (c : L (K := K)) (l : laurentDual f) :
    actualLineOverlapCoefficient f c • l = c • l := by
  apply LinearMap.ext
  intro x
  rw [actualFiniteAlgebraDualModule_smul_apply]
  change l (algebraMap (L (K := K)) (overlapRing f) c * x) = c • l x
  rw [← Algebra.smul_def, map_smul]

private def LaurentGroundEquiv : overlapDual f ≃ₗ[K] laurentDual f := by
  let e := actualFiniteProjectiveLineLaurentCoefficientDualEquiv f
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro k x
  change e (affineGroundConstants (q f) (sourceOverlap f) k • x) = k • e x
  rw [actualLineOverlapCoefficient_ground, map_smul, scale_agrees]
  rw [LaurentPolynomial.C_eq_algebraMap, IsScalarTower.algebraMap_smul]

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem LaurentGroundEquiv_apply (x : overlapDual f) :
    LaurentGroundEquiv f x = actualFiniteProjectiveLineLaurentCoefficientDualEquiv f x := rfl

variable (hC : ∀ i (x : X), x ∈ sourceChart f i →
  ∃ C : ActualProjectiveLineFixedChartMonicPresentation f i, f x ∈ C.val.openSet)

private abbrev readout (i : Bool) :=
  actualFiniteProjectiveLineChartDualLaurentRestriction f i

private def readoutLinear (i : Bool) : chartDual f i →ₗ[K] laurentDual f :=
  (LaurentGroundEquiv f).toLinearMap.comp (actualCanonicalChartDualRestriction f F hC i)

private theorem readoutLinear_apply (i : Bool) (u : chartDual f i) :
    readoutLinear f F hC i u = readout f i u := by
  let := actualFiniteProjectiveLineDualOverlapAlgebra f i
  change LaurentGroundEquiv f (actualCanonicalChartDualRestriction f F hC i u) = _
  rw [LaurentGroundEquiv_apply f, actualCanonicalChartDualRestriction_apply]
  rfl

private abbrev pairs := (actualCanonicalFiniteDualDifference f F hC).ker

private theorem pair_eq (z : chartDual f false × chartDual f true) :
    z ∈ pairs f F hC ↔ readout f true z.2 = (α (K := K)) • readout f false z.1 := by
  let e := actualFiniteProjectiveLineLaurentCoefficientDualEquiv f
  have h : actualCanonicalFiniteDualDifference f F hC z = 0 ↔
      actualCanonicalChartDualRestriction f F hC true z.2 =
        -(actualLineOverlapCoefficient f (T (-2))) •
          actualCanonicalChartDualRestriction f F hC false z.1 := by
    change -(-(actualLineOverlapCoefficient f (T (-2))) •
      actualCanonicalChartDualRestriction f F hC false z.1) +
      actualCanonicalChartDualRestriction f F hC true z.2 = 0 ↔ _
    rw [← sub_eq_neg_add, sub_eq_zero]
  change actualCanonicalFiniteDualDifference f F hC z = 0 ↔ _
  rw [h, ← e.injective.eq_iff, map_smul, ← map_neg]
  have hr (i : Bool) (x : chartDual f i) :
      e (actualCanonicalChartDualRestriction f F hC i x) = readout f i x := by
    rw [← LaurentGroundEquiv_apply]
    exact readoutLinear_apply f F hC i x
  rw [scale_agrees, hr true, hr false]

omit [X.IsSeparated] [IsFinite f] [Flat f] [CharZero K] [AlgebraicGeometry.IsReduced X] in
private theorem overlapBelow (i : Bool) : sourceOverlap f ≤ sourceChart f i := by
  change f ⁻¹ᵁ (lineOverlap K).opensRange ≤ sourceChart f i
  rw [lineOverlap_range, f.preimage_inf]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev res (i : Bool) := (X.presheaf.map (homOfLE (overlapBelow f i)).op)

set_option maxHeartbeats 1500000 in
-- Read regularity on exactly the two original restricted source charts.
private theorem pair_regular (z : pairs f F hC) :
    readout f true z.val.2 ∈ actualFiniteProjectiveLine_residueDual f (unitModule (X := X)) := by
  rw [actualFiniteProjectiveLine_residueDual_mem_iff_regular]
  constructor
  · intro u k hk
    change (readout f true z.val.2 (res f true u)).coeff k = 0
    have h := (actualFiniteProjectiveLineChartDualLaurentRestriction_mem_range_iff f true _).mp
      ⟨z.val.2, rfl⟩ u
    exact (actualLineLaurent_positive_range_iff _).mp h k hk
  · intro u k hk
    change (readout f true z.val.2 (res f false u)).coeff k = 0
    rw [(pair_eq f F hC z.val).mp z.property]
    have h := (actualFiniteProjectiveLineChartDualLaurentRestriction_mem_range_iff f false _).mp
      ⟨z.val.1, rfl⟩ u
    obtain ⟨p, hp⟩ := h
    apply (actualLineLaurent_negative_differential_range_iff _).mp ?_ k hk
    refine ⟨p, ?_⟩
    change -(T (-2) : L (K := K)) * lineLaurentPolynomial K false p =
      -(T (-2) : L (K := K)) * readout f false z.val.1 (res f false u)
    rw [hp]

set_option maxHeartbeats 2400000 in
-- Lift both genuine Laurent regularity conditions through the original chart coefficient rings.
private theorem exists_pair_of_regular
    (l : actualFiniteProjectiveLine_residueDual f (unitModule (X := X))) :
    ∃ z : pairs f F hC, readout f true z.val.2 = l.val := by
  have h :=
    (actualFiniteProjectiveLine_residueDual_mem_iff_regular f (unitModule (X := X)) l.val).mp
      l.property
  have hp : l.val ∈ Set.range (readout f true) := by
    apply (actualFiniteProjectiveLineChartDualLaurentRestriction_mem_range_iff f true _).mpr
    intro b
    exact (actualLineLaurent_positive_range_iff _).mpr (h.1 b)
  have hn : (γ (K := K)) • l.val ∈ Set.range (readout f false) := by
    apply (actualFiniteProjectiveLineChartDualLaurentRestriction_mem_range_iff f false _).mpr
    intro b
    obtain ⟨p, h₀⟩ := (actualLineLaurent_negative_differential_range_iff _).mpr (h.2 b)
    refine ⟨p, ?_⟩
    change (α (K := K)) * lineLaurentPolynomial K false p = l.val (res f false b) at h₀
    change lineLaurentPolynomial K false p = (γ (K := K)) * l.val (res f false b)
    rw [← h₀, ← mul_assoc, γ_mul_α, one_mul]
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hp
  have hw : (a, b) ∈ pairs f F hC := by
    apply (pair_eq f F hC _).mpr
    change readout f true b = (α (K := K)) • readout f false a
    rw [ha, hb, ← mul_smul, α_mul_γ, one_smul]
  exact ⟨⟨(a, b), hw⟩, hb⟩

set_option maxHeartbeats 1400000 in
-- The actual affine readouts are faithful on each original chart.
private def pairsEquivRegular : pairs f F hC ≃ₗ[K]
    actualFiniteProjectiveLine_residueDual f (unitModule (X := X)) := by
  let E := ((readoutLinear f F hC true).comp (LinearMap.snd _ _ _)).comp
    (pairs f F hC).subtype
  have hE (z : pairs f F hC) : E z = readout f true z.val.2 :=
    readoutLinear_apply f F hC true z.val.2
  let d := E.codRestrict _ (fun z => by rw [hE]; exact pair_regular f F hC z)
  refine LinearEquiv.ofBijective d ⟨?_, ?_⟩
  · intro a b hab
    have hz := congrArg Subtype.val hab
    change E a = E b at hz
    rw [hE, hE] at hz
    apply Subtype.ext
    apply Prod.ext
    · apply actualFiniteProjectiveLineChartDualLaurentRestriction_injective f false
      have hα : IsUnit (α (K := K)) := (LaurentPolynomial.isUnit_T (R := K) (-2)).neg
      apply hα.smul_left_cancel.mp
      exact ((pair_eq f F hC a.val).mp a.property).symm.trans
        (hz.trans ((pair_eq f F hC b.val).mp b.property))
    · exact actualFiniteProjectiveLineChartDualLaurentRestriction_injective f true hz
  · intro l
    obtain ⟨z, hz⟩ := exists_pair_of_regular f F hC l
    exact ⟨z, Subtype.ext ((hE z).trans hz)⟩

/-- Whole-curve original canonical sections are exactly the actual
regular Laurent-linear duals of the original structural module. -/
def actualCanonicalGlobalSectionsEquivRegularLaurentDual :
    ((affineGroundModuleSheafFunctor (q f)).obj (actualCanonicalModuleAtlasLine F)).obj.obj (op ⊤)
      ≃ₗ[K] actualFiniteProjectiveLine_residueDual f (unitModule (X := X)) :=
  (actualCanonicalGlobalSectionsEquivFiniteDualPairs f F hC).trans (pairsEquivRegular f F hC)

end WP.AlgebraicGeometry.MarkedCurves
