import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutWP
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutOrientation

/-! Finite oriented refinement multiplies the actual original ordered
cover's unnormalised marked coset sum by the exact orientation index. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000

open Set Function MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n r : ℕ} {hg : WP.Stable g n}
  (S : ClassicalWPTypeSource B g n hg) (b : Fin r → PSLAxis S.reference.val)
local notation "M" => MarkedClass S.referencePeripheral
local notation "K" => MappingClass S.referencePeripheral S.markingGroup
local notation "J" => referenceOrderedTupleStabilizer S.markingGroup (fun i => (b i).deck)
local notation "L" => referenceOrderedOrientedStabilizer S.markingGroup b
local notation "ρ" => markedToReferenceOrderedCutCover S (fun i => (b i).deck)

local instance sourceMarkingAction : MulAction K M := S.markingAction.action

/-- The genuinely orientation-preserving stabilizer inside the complete
original marking group. -/
def referenceOrientedAmbientStabilizer : Subgroup K := (L).map (J).subtype

private theorem referenceOrientedAmbientStabilizer_le : referenceOrientedAmbientStabilizer S b ≤ J := by
  intro k hk
  obtain ⟨j,_,rfl⟩ := Subgroup.mem_map.mp hk
  exact j.property

private theorem referenceOrientedAmbientStabilizer_subgroupOf :
    (referenceOrientedAmbientStabilizer S b).subgroupOf J = L := by
  ext j
  change j.val ∈ (L).map (J).subtype ↔ j ∈ L
  constructor
  · rintro ⟨k,hk,he⟩
    exact (Subtype.ext he : k = j) ▸ hk
  · exact fun hj => Subgroup.mem_map.mpr ⟨j,hj,rfl⟩

/-- Pointwise actual coset refinement of any weight on the unoriented
original cut cover, including all terms with infinite mass. -/
theorem reference_oriented_coset_sum_eq_index
    (l : SL2Lift (Deck S.reference.val)) [IsCancelSMul l.group ℍ]
    (F : ReferenceOrderedCutCover S (fun i => (b i).deck) → ℝ≥0∞) (x : M) :
    (∑' c : K ⧸ referenceOrientedAmbientStabilizer S b, F ((ρ) (c.out⁻¹ • x))) =
      (Nat.card (J ⧸ L) : ℝ≥0∞) * ∑' c : K ⧸ J, F ((ρ) (c.out⁻¹ • x)) := by
  let T := referenceOrientedAmbientStabilizer S b
  let U := T.subgroupOf J
  let e : K ⧸ T ≃ (K ⧸ J) × (J ⧸ U) := T.quotientEquivProdOfLE
    (referenceOrientedAmbientStabilizer_le S b)
  have hU : U = L := referenceOrientedAmbientStabilizer_subgroupOf S b
  let : Finite (J ⧸ L) := Finite.of_equiv _ (referenceOrderedOrientationEquiv S.markingGroup b l).symm
  let : Finite (J ⧸ U) := hU.symm ▸ inferInstanceAs (Finite (J ⧸ L))
  let : Fintype (J ⧸ U) := Fintype.ofFinite _
  have hCard : Fintype.card (J ⧸ U) = Nat.card (J ⧸ L) := by
    rw [← Nat.card_eq_fintype_card,hU]
  let k (q : K ⧸ J) := F ((ρ) (q.out⁻¹ • x))
  have hOut (c : K ⧸ T) : (e c).1 = (QuotientGroup.mk c.out : K ⧸ J) := by
    nth_rw 1 [← Quotient.out_eq c]
    rfl
  have hEq (c : K ⧸ T) : F ((ρ) (c.out⁻¹ • x)) = k (e c).1 := by
    have he : ((e c).1.out : K ⧸ J) = (c.out : K ⧸ J) :=
      (Quotient.out_eq (e c).1).trans (hOut c)
    let j : J := ⟨(e c).1.out⁻¹*c.out,QuotientGroup.eq.mp he⟩
    have hJ : (ρ) (c.out⁻¹ • x) = (ρ) ((e c).1.out⁻¹ • x) :=
      (markedToReferenceOrderedCutCover_fibres S (fun i => (b i).deck) _ _).mpr
        ⟨j,by change ((e c).1.out⁻¹*c.out) • (c.out⁻¹ • x) = _; rw [← mul_smul,mul_inv_cancel_right]⟩
    exact congrArg F hJ
  calc
    _ = ∑' c : K ⧸ T, k (e c).1 := tsum_congr hEq
    _ = ∑' p : (K ⧸ J) × (J ⧸ U), k p.1 := e.tsum_eq (fun p : (K ⧸ J) × (J ⧸ U) => k p.1)
    _ = (Nat.card (J ⧸ L) : ℝ≥0∞) * ∑' c : K ⧸ J, k c := by
      rw [ENNReal.tsum_prod']
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard,ENNReal.tsum_mul_left]

/-- The exact multiplicity appears once in the unnormalised original
ordered-cover integral when one uses its oriented coset refinement. -/
theorem reference_ordered_cut_wp_eq_oriented_coset_lintegral
    (l : SL2Lift (Deck S.reference.val)) [IsCancelSMul l.group ℍ] :
    ∃ τ : G.Moduli g n (fun _ => 0) → M, Measurable τ ∧ Function.RightInverse τ S.q ∧
      ∀ F : ReferenceOrderedCutCover S (fun i => (b i).deck) → ℝ≥0∞, Measurable F →
        Measurable (fun q => ∑' c : K ⧸ referenceOrientedAmbientStabilizer S b,
          F ((ρ) (c.out⁻¹ • τ q))) ∧
        (∫⁻ z, F z ∂referenceOrderedCutWP S (fun i => (b i).deck)) =
          (Nat.card (J ⧸ L) : ℝ≥0∞)⁻¹ *
            (∫⁻ q, ∑' c : K ⧸ referenceOrientedAmbientStabilizer S b,
              F ((ρ) (c.out⁻¹ • τ q)) ∂G.wpMeasure g n (fun _ => 0)) := by
  obtain ⟨τ,hτ,hRight,hMass⟩ := referenceOrderedCutWP_lintegral S (fun i => (b i).deck)
  refine ⟨τ,hτ,hRight,fun F hF => ?_⟩
  obtain ⟨hMeas,hI⟩ := hMass F hF
  have hPoint (q : G.Moduli g n (fun _ => 0)) := reference_oriented_coset_sum_eq_index S b l F (τ q)
  simp_rw [hPoint]
  refine ⟨measurable_const.mul hMeas,?_⟩
  rw [lintegral_const_mul _ hMeas,hI,← mul_assoc]
  let : Finite (J ⧸ L) := Finite.of_equiv _ (referenceOrderedOrientationEquiv S.markingGroup b l).symm
  have hPos : 0 < Nat.card (J ⧸ L) := Nat.card_pos
  rw [ENNReal.inv_mul_cancel (by exact_mod_cast hPos.ne') (ENNReal.natCast_ne_top _),one_mul]

end WP.V5.GenuineChildCut
