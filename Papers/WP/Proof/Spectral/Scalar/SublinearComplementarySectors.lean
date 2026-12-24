import Papers.WP.Proof.Spectral.Scalar.SublinearSectorSums
import Papers.WP.Proof.Spectral.V5CarrierBookkeepingStatements
import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.AllocationScalars

/-! The canonical genus-sector coordinates for an actual complementary
allocation in a fixed stratum of Appendix S. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CriticalMovingNumerics

open Finset WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

/-- The nonnegative factorial coordinate at a vertex stable before labeling. -/
def stableGenusLoss (D : ComplementaryAllocation) (i : Fin D.blocks) : ℕ :=
  (D.topologicalIndex i - 1).toNat

private theorem stable_loss_cast (D : ComplementaryAllocation) (i : Fin D.blocks)
    (hi : i ∈ D.stableVertices) :
    (stableGenusLoss D i : ℤ) = D.topologicalIndex i - 1 := by
  have ht : 1 ≤ D.topologicalIndex i := by simpa [stableVertices] using hi
  unfold stableGenusLoss
  omega

private theorem stable_loss_nat (D : ComplementaryAllocation) (i : Fin D.blocks) :
    stableGenusLoss D i = 2 * D.genus i + D.degree i - 3 := by
  unfold stableGenusLoss topologicalIndex
  omega

private theorem stable_loss_factorial (D : ComplementaryAllocation) (i : Fin D.blocks)
    (hi : i ∈ D.stableVertices) :
    stableGenusLoss D i = complexity (D.genus i) (D.degree i) - 1 := by
  have ht : 1 ≤ D.topologicalIndex i := by simpa [stableVertices] using hi
  rw [stable_loss_nat]
  unfold complexity topologicalIndex at *
  omega

private theorem absent_stable_genus (D : ComplementaryAllocation) (i : Fin D.blocks)
    (hi : i ∉ D.stableVertices) : D.genus i = 0 := by
  have htop : ¬1 ≤ D.topologicalIndex i := by simpa [stableVertices] using hi
  have hdegree := D.degree_pos i
  unfold topologicalIndex at htop
  omega

/-- The paper's (K), its outside loss (j=K-max z_i), and the stable
factorial product under any enumeration of the original stable vertices. -/
theorem complementary_stable_genus_coordinates (D : ComplementaryAllocation) (w : ℕ)
    (e : Fin w ↪ Fin D.blocks) (he : univ.map e = D.stableVertices) :
    (∑ j, stableGenusLoss D (e j)) = D.K.toNat ∧
    D.outsideTopology.toNat = D.K.toNat - univ.sup (fun j => stableGenusLoss D (e j)) ∧
    (∏ j, ((stableGenusLoss D (e j)).factorial : ℝ)) =
      (∏ i ∈ D.stableVertices, ((complexity (D.genus i) (D.degree i) - 1).factorial : ℝ)) := by
  have hroot : D.root ∈ D.stableVertices := by
    exact mem_filter.mpr ⟨mem_univ _, D.root_stable_before_cusps⟩
  have htopSum : (∑ i ∈ D.stableVertices, (D.topologicalIndex i - 1)) = D.K := by
    unfold ComplementaryAllocation.K ComplementaryAllocation.H
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hsum : (∑ i ∈ D.stableVertices, (stableGenusLoss D i : ℤ)) = D.K := by
    calc
      _ = ∑ i ∈ D.stableVertices, (D.topologicalIndex i - 1) := by
        exact sum_congr rfl (fun i hi => stable_loss_cast D i hi)
      _ = _ := htopSum
  have hK : 0 ≤ D.K := by
    rw [← hsum]
    positivity
  have hsum' : (∑ i ∈ D.stableVertices, stableGenusLoss D i) = D.K.toNat := by
    have hh : ((∑ i ∈ D.stableVertices, stableGenusLoss D i : ℕ) : ℤ) = D.K := by
      push_cast
      exact hsum
    omega
  have hrootmax : univ.sup (fun j => stableGenusLoss D (e j)) = stableGenusLoss D D.root := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      unfold stableGenusLoss topologicalIndex
      have ht := D.root_maximal (e j)
      omega
    · obtain ⟨j, hj, heq⟩ := mem_map.mp (he ▸ hroot)
      rw [← heq]
      exact Finset.le_sup (f := fun j => stableGenusLoss D (e j)) hj
  have hOut : D.outsideTopology + (D.topologicalIndex D.root - 1) = D.K := by
    have hh := sum_erase_add D.stableVertices (fun i => D.topologicalIndex i - 1) hroot
    exact hh.trans htopSum
  have hnout := D.deficit_split.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsum', ← he, sum_map]
  · rw [hrootmax]
    have hrootz := stable_loss_cast D D.root hroot
    omega
  · rw [← he, prod_map]
    apply prod_congr rfl
    intro j hj
    have he' : e j ∈ D.stableVertices := he ▸ mem_map.mpr ⟨j, hj, rfl⟩
    rw [stable_loss_factorial D (e j) he']

/-- The natural parameters in (S.8)–(S.11), read from the same topological
allocation as (S.5), with the nonnegative degree and deficit ranges
checked before converting to natural numbers. -/
theorem complementary_pattern_indices (D : ComplementaryAllocation) :
    1 ≤ D.carrierComplexity.toNat ∧
    1 ≤ D.stableVertices.card ∧
    D.stableVertices.card ≤ D.blocks ∧
    D.blocks ≤ D.carrierComplexity.toNat + 2 ∧
    D.deltaTopology.toNat + D.baseCusps.toNat = D.carrierComplexity.toNat + D.blocks ∧
    D.K.toNat + D.deltaTopology.toNat = 2 * D.g - 2 ∧
    D.baseDeficit.toNat + 1 = D.carrierComplexity.toNat + D.blocks ∧
    D.baseCusps.toNat ≤ D.baseDeficit.toNat + 1 := by
  have hm : 1 ≤ D.carrierComplexity := D.carrier_stable
  have hroot : D.root ∈ D.stableVertices := by
    exact mem_filter.mpr ⟨mem_univ _, D.root_stable_before_cusps⟩
  have hw : 1 ≤ D.stableVertices.card :=
    Finset.card_pos.mpr ⟨D.root, hroot⟩
  have hwb : D.stableVertices.card ≤ D.blocks := by
    simpa only [Fintype.card_fin] using D.stableVertices.card_le_univ
  have hb : 1 ≤ D.blocks := hw.trans hwb
  have hslots : D.blocks ≤ D.slots := by
    have hbound : (∑ _i : Fin D.blocks, (1 : ℕ)) ≤ ∑ i, D.degree i :=
      sum_le_sum (fun i _ => D.degree_pos i)
    have hbsum : D.blocks ≤ ∑ i, D.degree i := by simpa using hbound
    have hslots := D.slot_budget
    omega
  have hsf := D.deficit_split
  have hB : 0 ≤ D.baseCusps := by unfold baseCusps; positivity
  have hD : 0 ≤ D.baseDeficit := by unfold baseDeficit; omega
  have hK : 0 ≤ D.K := by
    have he : (∑ i ∈ D.stableVertices, (D.topologicalIndex i - 1)) = D.K := by
      unfold ComplementaryAllocation.K ComplementaryAllocation.H
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [← he]
    exact sum_nonneg (fun i hi => sub_nonneg.mpr
      ((mem_filter.mp hi).2))
  have hΔ : 0 ≤ D.deltaTopology := hsf.2.2.1
  have hKm : D.K + D.deltaTopology = 2 * (D.g : ℤ) - 2 := by
    unfold deltaTopology
    omega
  refine ⟨by omega, hw, hwb, ?_, ?_, by omega, ?_, ?_⟩
  · unfold carrierComplexity at hm ⊢
    omega
  · have he := hsf.2.1
    unfold baseDeficit at he
    omega
  · unfold baseDeficit
    omega
  · have h := hsf.2.2.2.2.2.1
    omega

/-- For a fixed stable stratum, restricting genus vectors to those stable
vertices preserves distinctness. Every other coordinate has genus zero. -/
private theorem genus_profiles_injective (b w : ℕ) (s : Finset (Fin b → ℕ))
    (degree : Fin b → ℕ) (e : Fin w ↪ Fin b)
    (hzero : ∀ g ∈ s, ∀ i, i ∉ Set.range e → g i = 0)
    (hstable : ∀ g ∈ s, ∀ j, 3 ≤ 2 * g (e j) + degree (e j)) :
    Set.InjOn (fun g : Fin b → ℕ => fun j => 2 * g (e j) + degree (e j) - 3)
      (s : Set (Fin b → ℕ)) := by
  intro f hf g hg hfg
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    have h := congrFun hfg j
    dsimp only at h
    have hF := hstable f hf j
    have hG := hstable g hg j
    omega
  · rw [hzero f hf i hi, hzero g hg i hi]

/-- Apply the exact factorial sector bound to distinct genus vectors of a
fixed pattern and stable stratum. The source's (j) is read from the actual
root-maximal complementary allocation. Distinctness of the factorial
coordinates follows from distinctness of the genus vectors. -/
theorem sublinear_complementary_factorial_sector_bounds :
    ∃ C : ℝ, 3 ≤ C ∧
    ∀ (g n r m b w B K Δ q : ℕ) (s : Finset (Fin b → ℕ)) (sector : Finset s)
      (degree : Fin b → ℕ) (e : Fin w ↪ Fin b) (data : s → ComplementaryAllocation)
      (hblocks : ∀ i, (data i).blocks = b)
      (_hgenusData : ∀ i (j : Fin b), (data i).genus (Fin.cast (hblocks i).symm j) = i.val j)
      (_hdegreeData : ∀ i (j : Fin b), (data i).degree (Fin.cast (hblocks i).symm j) = degree j)
      (_hstableData : ∀ i, univ.map (e.trans (Fin.castOrderIso (hblocks i).symm).toEquiv.toEmbedding) =
        (data i).stableVertices)
      (_hgenus : ∀ i, (data i).g = g)
      (_hsize : ∀ i, (data i).K.toNat = K)
      (_hthreshold : ∀ i ∈ sector, q ≤ (data i).outsideTopology.toNat)
      (_hr : 1 ≤ r) (_hm : 1 ≤ m) (_hw : 1 ≤ w) (_hwb : w ≤ b) (_hbm : b ≤ m + 2)
      (_hdeficit : Δ + B = m + b) (_hK : K + Δ = 2 * g - 2)
      (_hlarge : 4 * (n + (r + m) ^ 2) ≤ g) (_hq : q ≤ r + m),
      (∑ i ∈ sector,
        (∏ j ∈ (data i).stableVertices,
          ((complexity ((data i).genus j) ((data i).degree j) - 1).factorial : ℝ)) /
          ((2 * (data i).g - 2).factorial : ℝ)) ≤
        C ^ w * w * (q.factorial : ℝ) * (g : ℝ) ^ (-(Δ : ℤ) - (q : ℤ)) := by
  classical
  obtain ⟨C, hC, hsector⟩ :=
    sublinear_normalized_factorial_sector_bounds.{0}
  refine ⟨C, hC, ?_⟩
  intro g n r m b w B K Δ q s sector degree e data hblocks hgenusData hdegreeData hstableData
    hgenus hsize hthreshold hr hm hw hwb hbm hdeficit hK hlarge hq
  let z (v : Fin b → ℕ) (j : Fin w) := 2 * v (e j) + degree (e j) - 3
  let eD (i : s) : Fin w ↪ Fin (data i).blocks :=
    e.trans (Fin.castOrderIso (hblocks i).symm).toEquiv.toEmbedding
  have hz (i : s) (j : Fin w) : z i.val j = stableGenusLoss (data i) (eD i j) := by
    change z i.val j = stableGenusLoss (data i) (Fin.cast (hblocks i).symm (e j))
    rw [stable_loss_nat, hgenusData, hdegreeData]
  have hdata (i : s) := complementary_stable_genus_coordinates (data i) w (eD i) (hstableData i)
  have hsum (i : s) : (∑ j, z i.val j) = K := by
    simp_rw [hz]
    rw [(hdata i).1, hsize]
  have hcut (i : s) (hi : i ∈ sector) : q ≤ K - univ.sup (z i.val) := by
    have heq : z i.val = fun j => stableGenusLoss (data i) (eD i j) := funext (hz i)
    rw [heq, ← hsize i, ← (hdata i).2.1]
    exact hthreshold i hi
  have hprofile := genus_profiles_injective b w s degree e
    (fun v hv j hj => by
      let i : s := ⟨v, hv⟩
      change i.val j = 0
      rw [← hgenusData i]
      apply absent_stable_genus (data i)
      rw [← hstableData i]
      intro h
      obtain ⟨j', _, eq⟩ := mem_map.mp h
      have hval : e j' = j := by
        apply Fin.ext
        exact congrArg (fun a : Fin (data i).blocks => a.val) eq
      exact hj ⟨_, hval⟩)
    (fun v hv j => by
      let i : s := ⟨v, hv⟩
      have he' : eD i j ∈ (data i).stableVertices :=
        (hstableData i) ▸ mem_map.mpr ⟨j, mem_univ _, rfl⟩
      have ht : 1 ≤ (data i).topologicalIndex (eD i j) := by simpa [stableVertices] using he'
      change 1 ≤ 2 * ((data i).genus (Fin.cast (hblocks i).symm (e j)) : ℤ) - 2 +
        (data i).degree (Fin.cast (hblocks i).symm (e j)) at ht
      rw [hgenusData, hdegreeData] at ht
      change 3 ≤ 2 * i.val (e j) + degree (e j)
      omega)
  have hiZ : Set.InjOn (fun i : s => z i.val) (sector : Set s) := by
    intro i _ j _ heq
    exact Subtype.ext (hprofile i.property j.property heq)
  have heq (i : s) :
      (∏ j ∈ (data i).stableVertices,
        ((complexity ((data i).genus j) ((data i).degree j) - 1).factorial : ℝ)) =
        ∏ j, ((z i.val j).factorial : ℝ) := by
    simp_rw [hz]
    exact (hdata i).2.2.symm
  -- Use the common genus to put the denominator outside the finite sum.
  simp_rw [hgenus, heq]
  rw [← sum_div]
  exact hsector sector g n r m b w B K Δ q hr hm hw hwb hbm hdeficit hK hlarge hq
    (fun i => z i.val) (fun i _ => hsum i) hcut hiZ

end WP.V5.Stage1.CriticalMovingNumerics
