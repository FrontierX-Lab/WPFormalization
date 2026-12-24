import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianFlatCochainDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointGeometricAugmentedPoleCech
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Exact poles in the actual original genus-one family over a Noetherian rational algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [Algebra ℚ R] [IsNoetherianRing R]
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev σ := F.prestable.marks (0 : Fin 1)

variable {U V : (X F).Opens} (A : ActualPolarAffineRefinement U V)

/-- The corrected complex on the actual original family is exact by the original
affine geometric prime fibres and faithfully flat descent. -/
theorem actualStableOnePoint_noetherianPoleAugmentedCech_exact
    (hU : IsAffineOpen U) (hCover : U ⊔ V = ⊤)
    (hV : (V : Set (X F)) = (Set.range (σ F))ᶜ)
    (hs : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ σ F ⁻¹ᵁ U)
    (t : Γ(X F, U))
    (hKer : RingHom.ker (actualMarkedOpenEvaluation (σ F) U hs) = Ideal.span {t})
    (w : Γ(X F, U ⊓ V)) (hInv : actualPoleRestrict inf_le_left t * w = 1) :
    let C := actualPoleAugmentedCech F A w
    Function.Injective (C.d 0 1).hom ∧
      ∀ j, Function.Exact (C.d j (j + 1)).hom (C.d (j + 1) (j + 2)).hom := by
  let : IsProper (q F) := F.prestable.proper
  let : Flat (q F) := F.prestable.flat
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  apply actualFlatCochainExact_of_primeFibres (actualPoleAugmentedCech F A w)
  · exact actualCochainClassAugmentation_flat _ _ _
      (actualStructureAugmentedOrderedCech_flat (q F) A.opens A.affine)
  · intro I hI
    let K := I.ResidueField
    let L := AlgebraicClosure K
    let : CharZero K := charZero_of_injective_ringHom
      ((algebraMap R K).comp (algebraMap ℚ R)).injective
    exact actualCochainScalarExact_descend_tower (S := K) (T := L) (actualPoleAugmentedCech F A w)
      (actualStableOnePoint_geometricPoleAugmentedCech_scalarExact (K := L) F A
        hU hCover hV hs t hKer w hInv)

set_option maxHeartbeats 2100000 in
-- The actual coboundary correction glues as a section on the original punctured open.
/-- The original punctured open has an exact normalized function of every pole order at least
two. The punctured open's affineness is not an input to this step. -/
theorem exists_actualStableOnePoint_originalNoetherianHigherPole
    (hU : IsAffineOpen U) (hCover : U ⊔ V = ⊤)
    (hV : (V : Set (X F)) = (Set.range (σ F))ᶜ)
    (hs : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ σ F ⁻¹ᵁ U)
    (t : Γ(X F, U)) (hBasic : (X F).basicOpen t = U ⊓ V)
    (hKer : RingHom.ker (actualMarkedOpenEvaluation (σ F) U hs) = Ideal.span {t})
    (n : ℕ) : ∃ (a : Γ(X F, U)) (f : Γ(X F, V)), ActualPrincipalPoleEquation U V t (n + 2) a f := by
  let : IsProper (q F) := F.prestable.proper
  let : IsLocallyNoetherian (X F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let : CompactSpace ↥(X F) := QuasiCompact.compactSpace_of_compactSpace (q F)
  let : IsNoetherian (X F) := ⟨⟩
  obtain ⟨A⟩ := exists_actualPolarAffineRefinement hU
    (NoetherianSpace.isCompact (V : Set (X F)))
  let W := U ⊓ V
  let M := affineGroundStructureModuleSheaf (q F)
  let O := actualPolarOpenPair U V
  let : Algebra R Γ(X F, W) := (affineGroundConstants (q F) W).hom.toAlgebra
  let : Algebra R Γ(X F, U) := (affineGroundConstants (q F) U).hom.toAlgebra
  let r : Γ(X F, U) →ₐ[R] Γ(X F, W) :=
    { toRingHom := (actualPoleRestrict inf_le_left).hom
      commutes' := fun c => actualPoleRestrict_comp inf_le_left le_top
        (WP.Geometry.GroundSections.constants (q F) c) }
  let s : Γ(X F, V) →+* Γ(X F, W) := (actualPoleRestrict inf_le_right).hom
  let tW := r t
  have ht : IsUnit tW := by
    change IsUnit (actualPoleRestrict (show W ≤ U from inf_le_left) t)
    rw [← actualPoleRestrict_comp hBasic.ge ((X F).basicOpen_le t)]
    exact ((X F).toRingedSpace.isUnit_res_basicOpen t).map (actualPoleRestrict hBasic.ge).hom
  let w : Γ(X F, W) := ↑ht.unit⁻¹
  have hInv : tW * w = 1 := calc
    _ = (↑ht.unit : Γ(X F, W)) * w := congrArg (· * w) ht.unit_spec.symm
    _ = 1 := ht.unit.val_inv
  have hExact := actualStableOnePoint_noetherianPoleAugmentedCech_exact
    F A hU hCover hV hs t hKer w hInv
  let D := actualPoleAugmentedCech F A w
  let C := actualStructureAugmentedOrderedCech (q F) A.opens
  let Z := actualPoleOrderedCycle F A (w ^ (n + 2))
  let wCycle : C.X 2 := (actualPoleOrderedCycle F A w).val
  let zCycle : C.X 2 := Z.val
  have hZ : D.d 2 3 zCycle = 0 := by
    rw [actualCochainClassAugmentation_d_succ_succ _ _ _ 0]
    change (actualStructureAugmentedOrderedCech (q F) A.opens).d 2 3 zCycle = 0
    rw [actualStructureAugmentedOrderedCech_d_succ]
    exact Z.property
  obtain ⟨⟨a, c⟩, ha⟩ := (hExact.2 1 zCycle).mp hZ
  change D.d 1 2 (a, c) = zCycle at ha
  rw [actualCochainClassAugmentation_d_one] at ha
  change (actualStructureAugmentedOrderedCech (q F) A.opens).d 1 2 a + c • wCycle =
    zCycle at ha
  rw [actualStructureAugmentedOrderedCech_d_succ] at ha
  let z := w ^ (n + 2) - c • w
  have hz : actualTwoOpenObstructionOnRefinement M O A.opens A.label A.refines z = 0 := by
    apply (actualRefinedTwoOpenOrderedCocycle_mem_boundary_iff M O A.opens A.label A.refines z).mp
    refine ⟨a, ?_⟩
    change _ = (actualRefinedTwoOpenOrderedCocycle M O A.opens A.label A.refines
      (w ^ (n + 2) - c • w)).val
    rw [map_sub, map_smul]
    exact eq_sub_of_add_eq ha
  obtain ⟨u', f', hDiff'⟩ := actualTwoOpenObstructionOnRefinement_zero_lifts
    M O A.opens A.label A.refines A.covers z hz
  let u : Γ(X F, U) := u'
  let f : Γ(X F, V) := f'
  have hDiff : s f - r u = z := hDiff'
  let a' := t ^ (n + 1) * u - t ^ n * algebraMap R Γ(X F, U) c
  refine ⟨a', f, ?_⟩
  change tW ^ (n + 2) * s f = r (1 + t * a')
  have hPower : tW ^ (n + 2) * w ^ (n + 2) = 1 := by rw [← mul_pow, hInv, one_pow]
  have hLower : tW ^ (n + 2) * w = tW ^ (n + 1) := by
    rw [pow_succ tW (n + 1), mul_assoc, hInv, mul_one]
  calc
    _ = tW ^ (n + 2) * (z + r u) := congrArg (tW ^ (n + 2) * ·) (sub_eq_iff_eq_add.mp hDiff)
    _ = 1 - c • tW ^ (n + 1) + tW ^ (n + 2) * r u := by
      dsimp only [z]
      rw [mul_add, mul_sub, hPower, mul_smul_comm, hLower]
    _ = r (1 + t * a') := by
      simp only [a', map_add, map_one, map_mul, map_sub, map_pow, r.commutes, Algebra.smul_def]
      change 1 - algebraMap R Γ(X F, W) c * tW ^ (n + 1) + tW ^ (n + 2) * r u =
        1 + tW * (tW ^ (n + 1) * r u - tW ^ n * algebraMap R Γ(X F, W) c)
      rw [pow_succ' tW (n + 1), pow_succ' tW n]
      ring

end WP.AlgebraicGeometry.MarkedCurves
