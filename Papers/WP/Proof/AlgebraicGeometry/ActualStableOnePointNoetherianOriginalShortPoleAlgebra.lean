import Papers.WP.Proof.AlgebraicGeometry.ActualGenusOneRelativeShortPoleAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointAugmentedPoleReadouts
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechObstructionRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenResidueSectionLift

/-! The original augmented pole complex gives the short affine coordinate algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] [IsNoetherianRing R]

private theorem localAffineGroundConstants_top {K : Type} [CommRing K] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of K)) :
    affineGroundConstants p ⊤ = constants p :=
  congrArg (fun a => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ a) p.appLE_eq_app

set_option maxHeartbeats 3100000 in
-- The differential, Laurent parameter, and marked evaluation use these same two opens.
/-- The original stable one-point curve over the Noetherian local base has a normalized
short affine coordinate algebra on the original affine marked complement. -/
theorem exists_actualStableOnePointNoetherianOriginalShortPoleAlgebra
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1)
    (U V : F.prestable.curve.Opens)
    (hAffineU : IsAffineOpen U) (hCover : U ⊔ V = ⊤)
    (hV : (V : Set F.prestable.curve) = (Set.range (F.prestable.marks 0))ᶜ)
    (hs : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ F.prestable.marks 0 ⁻¹ᵁ U)
    (t : Γ(F.prestable.curve, U)) (hReg : t ∈ nonZeroDivisorsRight Γ(F.prestable.curve, U))
    (hBasic : F.prestable.curve.basicOpen t = U ⊓ V)
    (hKer : RingHom.ker (actualMarkedOpenEvaluation (F.prestable.marks 0) U hs) = Ideal.span {t}) :
    let X := F.prestable.curve
    let q := F.prestable.projection
    letI := (affineGroundConstants q V).hom.toAlgebra
    ∃ (A B : R) (x y : Γ(X, V)) (a b : Γ(X, U)),
      (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t) ^ 2 *
        actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) x =
        actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (1 + t * a) ∧
      (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t) ^ 3 *
        actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) y =
        actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) (1 + t * b) ∧
      y ^ 2 = x ^ 3 + algebraMap R Γ(X, V) A * x + algebraMap R Γ(X, V) B ∧
      ∃ e : zChartAlgebra A B ≃ₐ[R] Γ(X, V),
        ∀ f : Polynomial (Polynomial R), e (AdjoinRoot.mk (zChartPolynomial A B) f) =
          RelativeGenusOne.actualGenusOneCubicEvaluation x y f := by
  let X := F.prestable.curve
  let q := F.prestable.projection
  let σ := F.prestable.marks (0 : Fin 1)
  let : IsProper q := F.prestable.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let O := actualPolarOpenPair U V
  let M := affineGroundStructureModuleSheaf q
  obtain ⟨A⟩ := exists_actualPolarAffineRefinement hAffineU
    (NoetherianSpace.isCompact (V : Set X))
  let W := U ⊓ V
  let : Algebra R Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let : Algebra R Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  let : Algebra R Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  let r := affineGroundRestriction q (show W ≤ U from inf_le_left)
  let s := affineGroundRestriction q (show W ≤ V from inf_le_right)
  let ε := actualMarkedOpenEvaluationAlgHom q σ (F.prestable.section_eq 0) U hs
  have hKerAlg : RingHom.ker ε.toRingHom = Ideal.span {t} := hKer
  let d := actualTwoOpenDifference (affineGroundStructureModuleSheaf q) O
  have hd (a : Γ(X, U)) (f : Γ(X, V)) : d (a, f) = s f - r a := rfl
  have hO : iSup O = ⊤ := by
    rw [iSup_bool_eq]
    exact (sup_comm V U).trans hCover
  let : Algebra Γ(X, U) Γ(X, W) := r.toRingHom.toAlgebra
  let : IsLocalization.Away t Γ(X, W) :=
    hAffineU.isLocalization_of_eq_basicOpen t (homOfLE inf_le_left) hBasic.symm
  have hUnit : IsUnit (r t) := IsLocalization.Away.algebraMap_isUnit t
  let w : Γ(X, W) := ↑hUnit.unit⁻¹
  have hInv : r t * w = 1 := by
    rw [← hUnit.unit_spec]
    exact hUnit.unit.val_inv
  have hInjective : Function.Injective r := by
    apply IsLocalization.injective (M := Submonoid.powers t) Γ(X, W)
    rintro _ ⟨n, rfl⟩
    rw [nonZeroDivisorsRight_eq_nonZeroDivisors] at hReg
    exact pow_mem hReg n
  have hExhaust (f : Γ(X, V)) : ∃ n, RelativeGenusOne.ActualPoleOrderLE r s t n f := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t (s f)
    change s f * (r t) ^ n = r a at ha
    exact ⟨n, a, ha.symm.trans (mul_comm _ _)⟩
  have hExact := actualStableOnePoint_noetherianPoleAugmentedCech_exact
    F A hAffineU hCover hV hs t hKer w hInv
  have hConstants := actualPoleAugmented_originalConstants_surjective F A w
    (A.iSup_eq_top hCover) (hExact.2 0)
  have hConstant (f : Γ(X, V)) (hf : RelativeGenusOne.ActualPoleOrderLE r s t 0 f) :
      ∃ c : R, algebraMap R Γ(X, V) c = f := by
    obtain ⟨a, ha⟩ := hf
    have hZero : d (a, f) = 0 := by
      rw [hd, sub_eq_zero]
      simpa [RelativeGenusOne.ActualPoleNumerator] using ha.symm
    obtain ⟨k, _, hk⟩ := exists_topSection_of_actualTwoOpenDifference_zero M O hO hZero
    obtain ⟨c, rfl⟩ := hConstants k
    refine ⟨c, ?_⟩
    change actualPoleRestrict (show V ≤ ⊤ from le_top) (constants q c) = f at hk
    have hTop := localAffineGroundConstants_top q
    rw [← hTop] at hk
    exact (ConcreteCategory.congr_hom
      (affineGroundConstants_restrict q (show V ≤ ⊤ from le_top)) c).symm.trans hk
  have hLow (f : Γ(X, V)) (hf : RelativeGenusOne.ActualPoleOrderLE r s t 1 f) :
      RelativeGenusOne.ActualPoleOrderLE r s t 0 f := by
    obtain ⟨a, ha⟩ := hf
    have hPole : r a = r t * s f := by
      simpa [RelativeGenusOne.ActualPoleNumerator] using ha
    let c := ε a
    have hMem : a - algebraMap R Γ(X, U) c ∈ RingHom.ker ε.toRingHom := by
      change ε (a - algebraMap R Γ(X, U) c) = 0
      rw [map_sub, ε.commutes]
      exact sub_self c
    rw [hKerAlg] at hMem
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hMem
    have hb' : a = t * b + algebraMap R Γ(X, U) c := sub_eq_iff_eq_add.mp hb
    have hDifference : s f - r b = c • w := by
      have hu : r t * s f = r t * r b + algebraMap R Γ(X, W) c := by
        rw [← hPole, hb', map_add, map_mul, r.commutes]
      have hInv' : w * r t = 1 := (mul_comm _ _).trans hInv
      have hSum : s f = r b + c • w := by
        calc
          _ = w * (r t * s f) := by rw [← mul_assoc, hInv', one_mul]
          _ = w * (r t * r b + algebraMap R Γ(X, W) c) := congrArg (w * ·) hu
          _ = _ := by rw [mul_add, ← mul_assoc, hInv', one_mul, Algebra.smul_def, mul_comm w _]
      exact sub_eq_iff_eq_add.mpr (hSum.trans (add_comm _ _))
    have hObs := actualTwoOpenObstructionOnRefinement_zero_of_difference M O
      A.opens A.label A.refines b f (c • w) hDifference
    have hZero := actualPoleAugmented_scalar_eq_zero_of_boundary F A w (hExact.2 0) c hObs
    have hEq : s f - r b = 0 := by simpa only [hZero, zero_smul] using hDifference
    refine ⟨b, ?_⟩
    simpa [RelativeGenusOne.ActualPoleNumerator] using (sub_eq_zero.mp hEq).symm
  obtain ⟨a, x, hx⟩ := exists_actualStableOnePoint_originalNoetherianHigherPole
    F hAffineU hCover hV hs t hBasic hKer 0
  obtain ⟨b, y, hy⟩ := exists_actualStableOnePoint_originalNoetherianHigherPole
    F hAffineU hCover hV hs t hBasic hKer 1
  have hx' : RelativeGenusOne.ActualPoleNumerator r s t 2 x (1 + t * a) := hx.symm
  have hy' : RelativeGenusOne.ActualPoleNumerator r s t 3 y (1 + t * b) := hy.symm
  have hTwo : IsUnit (2 : R) := by
    have h : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h.map (algebraMap ℚ R)
  have hThree : IsUnit (3 : R) := by
    have h : IsUnit (3 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h.map (algebraMap ℚ R)
  let i₂ : R := ↑hTwo.unit⁻¹
  let i₃ : R := ↑hThree.unit⁻¹
  have hi₂ : 2 * i₂ = 1 := by rw [← hTwo.unit_spec]; exact hTwo.unit.val_inv
  have hi₃ : 3 * i₃ = 1 := by rw [← hThree.unit_spec]; exact hThree.unit.val_inv
  obtain ⟨A, B, x', y', a', b', hx', hy', hEq, e', hRead⟩ :=
    exists_actualRelativeShortPoleAlgebra
      r s ε t hUnit hInjective hKerAlg hConstant hLow hExhaust x y a b hx' hy' i₂ i₃ hi₂ hi₃
  exact ⟨A, B, x', y', a', b', hx'.symm, hy'.symm, hEq, e', hRead⟩

end WP.AlgebraicGeometry.MarkedCurves
