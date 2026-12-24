import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistMean
import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierUnorderedCount

/-! The finite pool of actual fixed-energy deletion carriers retains the
bound on the sum of their physical cut lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w z

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Spectral
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CarrierCount
open WP.Geometry.HyperbolicCusps

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
  (β : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)

/-- Each actual simple-disjoint ordered carrier may contribute only when
its total length fits inside the original geometric collision budget. -/
abbrev TotalLengthRootPool (M : ℕ) (W : ℝ) :=
  Σ t : IntersectingCarrierType M, Σ r : ↥(Finset.Icc 1 t.val.2.2.val),
    Σ σ : {σ : Window B r.val W // (∑ i, (B).curves.length (σ.val i)) ≤ W},
      ↥(fixedTypeRoots (descriptor B hc l (β X) σ.val) t.val.1.val t.val.2.1.val t.val.2.2.val)

def totalLengthRootPoolEmbedding (M : ℕ) (W : ℝ) :
    TotalLengthRootPool A T AC X β M W ↪ TypedRootPool A T AC X β M W :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _) fun _ =>
    Function.Embedding.sigmaMap (Function.Embedding.refl _) fun _ =>
      Function.Embedding.sigmaMap (Function.Embedding.subtype _) fun _ =>
        Function.Embedding.refl _

theorem actual_total_length_root_pool_count_le
    {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
    (hg : Stable g n) (M : ℕ) (W : ℝ) :
    let β := Classical.choose (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels
      A AC.complete_domain W₀ g n hg)
    (Nat.card (TotalLengthRootPool A T AC X β M W) : ℝ≥0∞) ≤
      (M.factorial : ℝ≥0∞) * ∑ t : IntersectingCarrierType M,
        originalFixedTypeCatalogueCount A AC.complete_domain W₀ hg
          t.val.1.val t.val.2.1.val t.val.2.2.val W X := by
  intro β
  let c (t : IntersectingCarrierType M) (r : ℕ) (σ : Window B r W) : ℝ≥0∞ :=
    ((fixedTypeRoots (descriptor B hc l (β X) σ) t.val.1.val t.val.2.1.val t.val.2.2.val).card : ℝ≥0∞)
  let f (t : IntersectingCarrierType M) (r : ℕ) : ℝ≥0∞ :=
    ∑ σ : {σ : Window B r W // (∑ i, (B).curves.length (σ.val i)) ≤ W}, c t r σ.val
  have hCount :
      (Nat.card (TotalLengthRootPool A T AC X β M W) : ℝ≥0∞) =
        ∑ t : IntersectingCarrierType M, ∑ r ∈ Finset.Icc 1 t.val.2.2.val, f t r := by
    rw [Nat.card_eq_fintype_card]
    simp only [TotalLengthRootPool, Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => Finset.sum_coe_sort _ (f t))
  simp_rw [←original_fixed_type_length_count_eq_unordered]
  rw [hCount,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  unfold originalFixedTypeLengthCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hVal : f t r = ∑' σ : Window B r W,
      if (∑ i, (B).curves.length (σ.val i)) ≤ W then c t r σ else 0 := by
    rw [tsum_fintype, ←Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) _).symm
  have hR : r ≤ M := (Finset.mem_Icc.mp hr).2.trans (Nat.lt_succ_iff.mp t.val.2.2.isLt)
  have hOrder : (r.factorial : ℝ≥0∞) ≤ (M.factorial : ℝ≥0∞) := by exact_mod_cast Nat.factorial_le hR
  have hCancel : (r.factorial : ℝ≥0∞) * (r.factorial : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _)
  change f t r ≤ (M.factorial : ℝ≥0∞) * ((r.factorial : ℝ≥0∞)⁻¹ *
    ∑' σ : Window B r W, if (∑ i, (B).curves.length (σ.val i)) ≤ W then c t r σ else 0)
  rw [←hVal, ←mul_assoc]
  calc
    _ = ((r.factorial : ℝ≥0∞) * (r.factorial : ℝ≥0∞)⁻¹) * f t r := by rw [hCancel,one_mul]
    _ ≤ _ := mul_le_mul' (mul_le_mul' hOrder le_rfl) le_rfl

end WP.V5.Stage1.FixedEnergy
