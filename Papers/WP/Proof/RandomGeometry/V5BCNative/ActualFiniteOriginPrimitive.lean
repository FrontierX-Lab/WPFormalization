import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootCuspCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginFoldWord
import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicIndex

/-! The actual finite origin side cycle is primitive and lies in the unique
remaining cusp class after the literal leaf folds. -/

noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign)
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicCusps

variable {t : FiniteTree} (D : DevelopingRealization (.inl t))
local notation "Γ" => actualGroup D.atlas D.holonomy
local notation "l" => finiteAtlasLift D.atlas D.holonomy
local instance : DiscreteTopology (l).group := lift_discrete (Deck Γ) l
local instance : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
local instance : IsCancelSMul (l).group ℍ := lift_free (Deck Γ) l

def finiteOriginFoldWords : FreeGroup (OpeningFoldIndex t) ≃* Deck Γ :=
  (MonoidHom.ofInjective (openingFoldHom_injective D.atlas (le_rfl : (0 : ℝ) ≤ 0))).trans
    (MulEquiv.subgroupCongr (openingFoldGroup_zero_eq_old_holonomy D.atlas))

theorem finiteOriginFoldWords_coe (w : FreeGroup (OpeningFoldIndex t)) :
    (finiteOriginFoldWords D w : PSL2) = openingFoldHom D.atlas 0 w := rfl

private theorem finiteOriginFoldWords_leaf (v : OpeningFoldIndex t) :
    finiteOriginFoldWords D (FreeGroup.of v) = actualFiniteLeafDeck D.atlas D.holonomy v := by
  apply Subtype.ext
  change openingFoldHom D.atlas 0 (FreeGroup.of v) = _
  rw [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator_zero]
  rfl

theorem origin_factor_primitive (x : Deck Γ) (χ : Deck Γ →* Multiplicative ℤ)
    (hχ : Multiplicative.toAdd (χ x) = 1) :
    IsPrimitiveDeck Γ x := by
  constructor
  · rintro rfl
    rw [map_one] at hχ
    exact (zero_ne_one : (0 : ℤ) ≠ 1) hχ
  · intro y n hn he
    rw [←he,map_pow,toAdd_pow,nsmul_eq_mul] at hχ
    have hAbs := congrArg Int.natAbs hχ
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hAbs
    have hd : n ∣ 1 := ⟨_,hAbs.symm⟩
    exact (Nat.ne_of_gt (by omega : 1 < n)) (Nat.dvd_one.mp hd)

private theorem origin_factor_distinct (x : Deck Γ) (χ : Deck Γ →* Multiplicative ℤ)
    (hχ : 1 < Multiplicative.toAdd (χ x))
    (v : OpeningFoldIndex t)
    (hv : Multiplicative.toAdd (χ (actualFiniteLeafDeck D.atlas D.holonomy v)) = 1) :
    ¬∃ c : Deck Γ, x = c * actualFiniteLeafDeck D.atlas D.holonomy v * c⁻¹ ∨
      x = c * (actualFiniteLeafDeck D.atlas D.holonomy v)⁻¹ * c⁻¹ := by
  rintro ⟨c,h | h⟩
  · have he := congrArg (Multiplicative.toAdd ∘ χ) h
    simp only [Function.comp_apply,map_mul,map_inv,toAdd_mul,toAdd_inv,hv] at he
    linarith only [hχ,he]
  · have he := congrArg (Multiplicative.toAdd ∘ χ) h
    simp only [Function.comp_apply,map_mul,map_inv,toAdd_mul,toAdd_inv,hv] at he
    linarith only [hχ,he]

/-- The original finite side cycle yields the sole non-leaf primitive
cusp. Its literal SL lift fixes the ideal point zero in the root frame. -/
theorem exists_actual_finite_origin_primitive :
    ∃ a : primitiveParabolics (l).group,
      a.val.val 0 1 = 0 ∧
      ∀ v, actualFiniteLeafCusp D v ≠ Quotient.mk (parabolicCuspSetoid (l).group) a := by
  obtain ⟨w,A,hTarget,hWidth,hEval,hFix,hTrace,_⟩ := actual_origin_side_cycle_at_zero t D.atlas
  let E := finiteOriginFoldWords D
  let x := E w
  let z := (l).equivalence.symm x
  let χ := (openingTargetExponent t).comp E.symm.toMonoidHom
  let χall := (openingOriginTotalExponent t).comp E.symm.toMonoidHom
  have hχ : Multiplicative.toAdd (χ x) = 1 := by simpa [χ,x] using hTarget
  have hOther : 1 < Multiplicative.toAdd (χall x) := by
    have hN : 0 < (t.1.numLeaves : ℤ) := by exact_mod_cast BinaryTree.numLeaves_pos t.1
    simpa [χall,x,hWidth] using hN
  have hLeaf (v : OpeningFoldIndex t) :
      Multiplicative.toAdd (χall (actualFiniteLeafDeck D.atlas D.holonomy v)) = 1 := by
    rw [←finiteOriginFoldWords_leaf]
    simp [χall,E,openingOriginTotalExponent]
  have hPrim := origin_factor_primitive D x χ hχ
  have hz : z ≠ 1 := by
    intro h
    apply hPrim.1
    simpa only [z,MulEquiv.apply_symm_apply,map_one] using congrArg (l).equivalence h
  have hzPow (b : (l).group) (n : ℕ) (hn : 2 ≤ n) : b^n ≠ z := by
    intro h
    apply hPrim.2 ((l).equivalence b) n hn
    simpa only [z,MulEquiv.apply_symm_apply,map_pow] using congrArg (l).equivalence h
  have hSL : (QuotientGroup.mk z.val : PSL2) = QuotientGroup.mk A := by
    rw [(l).projects]
    change ((l).equivalence ((l).equivalence.symm x) : PSL2) = _
    rw [MulEquiv.apply_symm_apply]
    exact hEval
  have hZ : z.val = A ∨ z.val = -A := WP.V5.Local.BorderedWP.TraceCoordinates.sl_mk_eq_sign _ _ hSL
  have hzTrace : |Matrix.trace z.val.val| = 2 := by
    rcases hZ with h | h
    · rwa [h]
    · rw [h]
      change |Matrix.trace (-A.val)| = 2
      rw [Matrix.trace_neg,abs_neg,hTrace]
  let a : primitiveParabolics (l).group := ⟨z,hz,hzTrace,hzPow⟩
  refine ⟨a,?_,?_⟩
  · change z.val 0 1 = 0
    rcases hZ with h | h
    · rwa [h]
    · rw [h]
      change -(A 0 1) = 0
      rw [hFix,neg_zero]
  · intro v h
    apply origin_factor_distinct D x χall hOther v (hLeaf v)
    obtain ⟨c,hc | hc⟩ := (parabolicCuspClass_eq_iff (l).group
      (actualFiniteLeafPrimitive D v) a).mp h
    · refine ⟨(l).equivalence c,Or.inl ?_⟩
      simpa [a,z,actualFiniteLeafPrimitive] using congrArg (l).equivalence hc
    · refine ⟨(l).equivalence c,Or.inr ?_⟩
      simpa [a,z,actualFiniteLeafPrimitive] using congrArg (l).equivalence hc

end WP.V5.Brownian.BC.FiniteForestGeometry
