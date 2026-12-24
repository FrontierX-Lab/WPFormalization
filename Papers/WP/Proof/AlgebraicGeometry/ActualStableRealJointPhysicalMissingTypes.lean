import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTypeVolume

/-! The difference from the two-cut formula consists exactly of unseen ordered types. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


open Leading.Fixed.Trinion

local notation "C₀" => census hS hd i σ

variable (hr : 1 < pantsDimension S.g S.n) {L : List ℝ} (B : BoundaryList S i L)

theorem twoCut_total (g : ℕ) (x : ℝ) (L : List ℝ) :
    twoCutVolume g x L = 1 / 2 * ∑ k, typeVolume g x L k := by
  rw [twoCutVolume,← mul_add,Fintype.sum_option,Fintype.sum_prod_type]
  congr 2
  unfold splitVolumeSum
  rw [← Finset.sum_coe_sort (Finset.range (g + 1))
    (fun k => ∑ I ∈ (Finset.range L.length).powerset,
      splitCutVolume g k (fun i => decide (i ∈ I)) x L)]
  apply Finset.sum_congr rfl
  intro k _
  exact (Finset.sum_coe_sort (Finset.range L.length).powerset
    (fun I => splitCutVolume g k.val (fun j => decide (j ∈ I)) x L)).symm

def missingMass :=
  1 / 2 * ∑' k : {k // k ∉ Set.range (returnKind hS hd i σ hr B)},
    typeVolume S.g (S.L i) L k.val

theorem missingMass_nonneg : 0 ≤ missingMass hS hd i σ hr B :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => typeVolume_nonneg _ (hS i) _ _)

theorem twoCut_detected :
    (interiorMass hS hd i σ).toReal + missingMass hS hd i σ hr B =
      twoCutVolume S.g (S.L i) L := by
  classical
  let r := returnKind hS hd i σ hr B
  let f := typeVolume S.g (S.L i) L
  let _ := Fintype.ofInjective r (returnKind_injective hS hd i σ hr B)
  let _ : Fintype (Set.range r) := Subtype.fintype (· ∈ Set.range r)
  have hs : ∑ v, (returnMass hS hd i σ v).toReal = ∑ k : Set.range r, f k.val :=
    Fintype.sum_equiv (Equiv.ofInjective r (returnKind_injective hS hd i σ hr B)) _ _
      (returnMass_type hS hd i σ hr B)
  rw [interiorMass,ENNReal.toReal_mul,tsum_fintype,ENNReal.toReal_sum
    (fun v _ => returnMass_finite hS hd i σ v),hs,missingMass,tsum_fintype,twoCut_total]
  have he : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
  rw [he,← mul_add]
  exact congrArg (1 / 2 * ·) (Fintype.sum_subtype_add_sum_subtype (· ∈ Set.range r) f)

theorem missingMass_zero_iff :
    missingMass hS hd i σ hr B = 0 ↔
      ∀ k : Kind S.g L, 0 < typeVolume S.g (S.L i) L k →
        k ∈ Set.range (returnKind hS hd i σ hr B) := by
  classical
  rw [missingMass,tsum_fintype,mul_eq_zero,or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => typeVolume_nonneg _ (hS i) _ _)]
  constructor
  · intro h k hk
    by_contra hne
    exact hk.ne' (h ⟨k,hne⟩ (Finset.mem_univ _))
  intro h k _
  exact le_antisymm (le_of_not_gt fun ht => k.property (h k.val ht))
    (typeVolume_nonneg _ (hS i) _ _)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
