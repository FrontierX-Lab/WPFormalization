import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLinePowerClosedTestLifting
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLinePowerRationalTestEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedDegreeOneSectionConversion
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineSectionFiniteZeroLocus

/-! The original affine pencil and quadratic vanishing give a cubic
section attaining a prescribed value at the actual degree-one zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) {g : ℕ} (P : PrestableFieldFibre q g) (L : X.Modules)
  {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev Power (d : ℕ) := actualZariskiGluedLine O (fun i j => u L O F i j ^ d)
private abbrev rs {W V : X.Opens} (h : V ≤ W) := openCoefficientRestriction (X := X) h

set_option maxHeartbeats 3850000 in
-- Compare the exact degree-one morphism and its literal framed section on the original point.
include P in
/-- If a nonzero original line section vanishes at a rational point and
its nonvanishing is affine, quadratic vanishing gives all original cubic
values at that rational point. -/
theorem actualIntegralFramedCubic_rationalFrameEvaluation_surjective_at_zero
    (hO : iSup O = ⊤) (t : SheafOfModules.unit X.ringCatSheaf ⟶ L) (ht : t ≠ 0)
    (y : Spec (CommRingCat.of K) ⟶ X) (hy : y ≫ q = 𝟙 _)
    (hZero : (Scheme.Modules.pullback y).map t = 0)
    (hAffine : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (u L O F)
      (actualFramedDegreeOneSection L O F hO t)))
    (hNative : Subsingleton (actualNativeAffineModuleCohomology q (Power L O F 2) 1))
    {i : ι} (hi : ⊤ ≤ y ⁻¹ᵁ ((⊤ : X.Opens) ⊓ O i)) :
    Function.Surjective (actualLinePowerRationalFrameEvaluation O (u L O F) y hi (d := 3)) := by
  let z := actualFramedDegreeOneSection L O F hO t
  let V := actualZariskiLinePowerSections_nonvanishing O (u L O F) z
  let _ : IsProper q := P.proper
  let _ : IsClosedImmersion y := isClosedImmersion_of_comp_eq_id q y hy
  have hGeneric : ∀ Z (hZ : Z ∈ irreducibleComponents X), hZ.1.genericPoint ∈ V := by
    intro Z hZ
    have hZ' : Z = Set.univ := by
      rwa [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ
    obtain ⟨x, hx⟩ :=
      actualZariskiLinePowerSections_nonvanishing_nonempty_of_nonzero O (u L O F) z
        (fun _ => NoetherianSpace.isCompact _) (actualFramedDegreeOneSection_nonzero L O F hO t ht)
    have hxZ : x ∈ Z := hZ'.symm ▸ Set.mem_univ x
    have hGeneric := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hZ)
    exact (hGeneric.specializes hxZ).mem_open V.isOpen hx
  have hPull : actualFramedLinePower_pullbackOpen O (u L O F) y 1 ⊤ z = 0 := by
    apply Subtype.ext
    funext j
    exact congrArg (fun w => w.val j)
      (actualFramedDegreeOneSection_pullback_zero L O F hO y t hZero)
  have hEval := actualNodalFramedLinePower_globalClosedTest_lift_of_nativeH1_zero
    q P L O F y hO z hAffine hGeneric hPull hNative
  apply actualFramedLinePower_rationalFrameEvaluation_surjective O (u L O F) y hi 3 _ _ hEval
  · intro j
    change rs (show O j ≤ O j ⊓ O j from le_inf le_rfl le_rfl) (u L O F j j ^ 3) = 1
    rw [map_pow, actualOpenFrameTransition_diagonal O F, one_pow]
  · intro j k l
    simp only [u, map_pow, ← mul_pow]
    rw [actualOpenFrameTransition_cocycle O F j k l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

end WP.AlgebraicGeometry.MarkedCurves
