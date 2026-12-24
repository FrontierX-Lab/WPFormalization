import Papers.WP.Proof.Spectral.Huang.RawUpper.RawTailDomainDefinitions
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
universe u v
namespace WP.V5.Spectral
open WP.External Real Finset

lemma actual_stable_boundary_upper {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hs : WP.Stable g n)
    (hn : 1 ≤ n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    wpVolume G g n L ≤ cuspVolume G g n * exp ((∑ i, L i) / 2) := by
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g n L hs hL,
    WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
  exact (WP.boundaryVolumeModel_stable_upper P g n hs hn L hL).trans_eq (mul_comm _ _)

def carrierBoundaryLengths {k : ℕ} (a₀ : ℕ) (x : Fin k → ℝ) : Fin (a₀ + k) → ℝ :=
  Fin.append (fun _ => 0) x

def complementaryBoundaryLengths {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (B : p.Block) (x : Fin k → ℝ) :
    Fin (q.cusps B + B.val.card) → ℝ :=
  Fin.append (fun _ => 0) (fun j => x (B.val.orderEmbOfFin rfl j))

lemma sum_enumerated_slots {k : ℕ} (B : Finset (Fin k)) (x : Fin k → ℝ) :
    (∑ j : Fin B.card, x (B.orderEmbOfFin rfl j)) = ∑ i ∈ B, x i := by
  calc
    _ = ∑ i ∈ Finset.image (B.orderEmbOfFin rfl) univ, x i :=
      (sum_image (B.orderEmbOfFin rfl).injective.injOn).symm
    _ = _ := by rw [B.image_orderEmbOfFin_univ rfl]

lemma external_boundary_sum_le {k : ℕ} (p : CarrierPattern k) (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∑ B : p.Block, ∑ i ∈ B.val, x i) ≤ ∑ i, x i := by
  have hd : (p.blocks : Set (Finset (Fin k))).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact p.property.2.2.2.2.1 A hA B hB hne
  calc
    _ = ∑ B ∈ p.blocks, ∑ i ∈ B, x i := sum_coe_sort p.blocks _
    _ = ∑ i ∈ p.blocks.biUnion id, x i := (sum_biUnion hd).symm
    _ ≤ ∑ i, x i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hx i)

def labeledBoundaryWeight {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (x : Fin k → ℝ) : ℝ :=
  ((n.factorial : ℝ) / ((a₀.factorial : ℝ) * ∏ B : p.Block, (q.cusps B).factorial)) *
    (wpVolume G h₀ (a₀ + k) (carrierBoundaryLengths a₀ x) *
      ∏ B : p.Block, wpVolume G (q.genus B) (q.cusps B + B.val.card)
        (complementaryBoundaryLengths q B x)) / cuspVolume G g n

lemma labeledBoundaryWeight_upper {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (x : Fin k → ℝ)
    (hk : 1 ≤ k) (hs : 3 ≤ 2 * h₀ + a₀ + k) (hx : ∀ i, 0 ≤ x i) :
    labeledBoundaryWeight G q x ≤ q.labeledWeight G * exp (∑ i, x i) := by
  have hc : wpVolume G h₀ (a₀ + k) (carrierBoundaryLengths a₀ x) ≤
      cuspVolume G h₀ (a₀ + k) * exp ((∑ i, x i) / 2) := by
    have hh := actual_stable_boundary_upper G h₀ (a₀ + k) (by unfold WP.Stable; omega)
      (by omega) (carrierBoundaryLengths a₀ x)
      (by
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; simp [carrierBoundaryLengths]
        · intro j; simpa [carrierBoundaryLengths] using hx j)
    simpa [carrierBoundaryLengths, Fin.sum_univ_add] using hh
  have hB (B : p.Block) : wpVolume G (q.genus B) (q.cusps B + B.val.card)
      (complementaryBoundaryLengths q B x) ≤
      cuspVolume G (q.genus B) (q.cusps B + B.val.card) *
        exp ((∑ i ∈ B.val, x i) / 2) := by
    have hh := actual_stable_boundary_upper G (q.genus B) (q.cusps B + B.val.card)
      (by have hh := q.property.2.2 B; unfold WP.Stable; dsimp [ComplementaryAllocation.genus,
        ComplementaryAllocation.cusps] at *; omega)
      (by have hh := card_pos.mpr (p.block_nonempty B); omega)
      (complementaryBoundaryLengths q B x)
      (by
        intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; simp [complementaryBoundaryLengths]
        · intro j; simpa [complementaryBoundaryLengths] using hx (B.val.orderEmbOfFin rfl j))
    simpa [complementaryBoundaryLengths, Fin.sum_univ_add, sum_enumerated_slots] using hh
  have hprod : (∏ B : p.Block, wpVolume G (q.genus B) (q.cusps B + B.val.card)
      (complementaryBoundaryLengths q B x)) ≤
      (∏ B : p.Block, cuspVolume G (q.genus B) (q.cusps B + B.val.card)) *
        exp ((∑ B : p.Block, ∑ i ∈ B.val, x i) / 2) := by
    calc
      _ ≤ ∏ B : p.Block, (cuspVolume G (q.genus B) (q.cusps B + B.val.card) *
          exp ((∑ i ∈ B.val, x i) / 2)) := by
        apply prod_le_prod₀
        · intro B _; unfold wpVolume; positivity
        · intro B _; exact hB B
      _ = _ := by rw [prod_mul_distrib, ← exp_sum, ← sum_div]
  have hexp : exp ((∑ i, x i) / 2) *
      exp ((∑ B : p.Block, ∑ i ∈ B.val, x i) / 2) ≤ exp (∑ i, x i) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith [external_boundary_sum_le p x hx]
  have hnumer : wpVolume G h₀ (a₀ + k) (carrierBoundaryLengths a₀ x) *
      (∏ B : p.Block, wpVolume G (q.genus B) (q.cusps B + B.val.card)
        (complementaryBoundaryLengths q B x)) ≤
      (cuspVolume G h₀ (a₀ + k) *
        ∏ B : p.Block, cuspVolume G (q.genus B) (q.cusps B + B.val.card)) * exp (∑ i, x i) := by
    calc
      _ ≤ (cuspVolume G h₀ (a₀ + k) * exp ((∑ i, x i) / 2)) *
          ((∏ B : p.Block, cuspVolume G (q.genus B) (q.cusps B + B.val.card)) *
            exp ((∑ B : p.Block, ∑ i ∈ B.val, x i) / 2)) := by
        apply mul_le_mul hc hprod
        · apply prod_nonneg; intro B _; unfold wpVolume; positivity
        · unfold cuspVolume wpVolume; positivity
      _ = (cuspVolume G h₀ (a₀ + k) * ∏ B : p.Block,
          cuspVolume G (q.genus B) (q.cusps B + B.val.card)) *
          (exp ((∑ i, x i) / 2) * exp ((∑ B : p.Block, ∑ i ∈ B.val, x i) / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by
        apply mul_nonneg
        · unfold cuspVolume wpVolume; positivity
        · apply prod_nonneg; intro B _; unfold cuspVolume wpVolume; positivity)
  unfold labeledBoundaryWeight ComplementaryAllocation.labeledWeight
  calc
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnumer (by positivity)) (by unfold cuspVolume wpVolume; positivity)
    _ = _ := by ring

namespace CarrierPattern
abbrev Pair {k : ℕ} (p : CarrierPattern k) := {A : Finset (Fin k) // A ∈ p.pairs}
def pairRepresentative {k : ℕ} (p : CarrierPattern k) (A : p.Pair) : Fin k :=
  A.val.min' (card_pos.mp (by rw [p.pairs_card A.property]; norm_num))
def unpaired {k : ℕ} (p : CarrierPattern k) : Finset (Fin k) := univ \ p.pairs.biUnion id
def jacobian {k : ℕ} (p : CarrierPattern k) (x : Fin k → ℝ) : ℝ :=
  (∏ A : p.Pair, x (p.pairRepresentative A)) * ∏ i ∈ p.unpaired, x i

lemma edge_count_le {k : ℕ} (p : CarrierPattern k) :
    p.pairs.card + p.unpaired.card ≤ k := by
  have hd : (p.pairs : Set (Finset (Fin k))).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact p.property.2.2.2.1 A hA B hB hne
  have he : (p.pairs.biUnion id).card = 2 * p.pairs.card := by
    rw [card_biUnion hd]
    simp only [id_eq]
    calc
      _ = ∑ _A ∈ p.pairs, 2 := sum_congr rfl (fun A hA => p.pairs_card hA)
      _ = _ := by simp; omega
  have hh := card_le_card (subset_univ (p.pairs.biUnion id))
  simp only [card_univ, Fintype.card_fin] at hh
  have hu : p.unpaired.card = k - (p.pairs.biUnion id).card := by
    simp [unpaired, card_sdiff_of_subset (subset_univ _)]
  omega

lemma jacobian_nonneg {k : ℕ} (p : CarrierPattern k) (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ p.jacobian x := by
  unfold jacobian
  exact mul_nonneg (prod_nonneg (fun A _ => hx _)) (prod_nonneg (fun i _ => hx i))

lemma jacobian_upper {k : ℕ} (p : CarrierPattern k) (x : Fin k → ℝ)
    (hx : ∀ i, 0 ≤ x i) : p.jacobian x ≤ (1 + ∑ i, x i) ^ k := by
  have hΛ : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => hx i)
  have heach (i : Fin k) : x i ≤ 1 + ∑ j, x j := by
    have hh := single_le_sum (fun j _ => hx j) (mem_univ i)
    linarith
  have hp : (∏ A : p.Pair, x (p.pairRepresentative A)) ≤
      (1 + ∑ i, x i) ^ p.pairs.card := by
    calc
      _ ≤ ∏ _A : p.Pair, (1 + ∑ i, x i) := prod_le_prod₀ (fun A _ => hx _) (fun A _ => heach _)
      _ = _ := by simp [Pair]
  have hu : (∏ i ∈ p.unpaired, x i) ≤ (1 + ∑ i, x i) ^ p.unpaired.card := by
    calc
      _ ≤ ∏ _i ∈ p.unpaired, (1 + ∑ i, x i) := prod_le_prod₀ (fun i _ => hx i) (fun i _ => heach i)
      _ = _ := by simp
  unfold jacobian
  calc
    _ ≤ (1 + ∑ i, x i) ^ p.pairs.card * (1 + ∑ i, x i) ^ p.unpaired.card :=
      mul_le_mul hp hu (prod_nonneg (fun i _ => hx i)) (by positivity)
    _ = _ := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) p.edge_count_le
end CarrierPattern

/-- Slot lengths are induced by actual edge lengths precisely on this diagonal.
The bounds below hold even off this diagonal, so restricting to it loses nothing. -/
def PairedLengths {k : ℕ} (p : CarrierPattern k) (x : Fin k → ℝ) : Prop :=
  ∀ A ∈ p.pairs, ∀ i ∈ A, ∀ j ∈ A, x i = x j

def patternBoundaryTail {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∑ q : ComplementaryAllocation p g n h₀ a₀,
    if R + 1 ≤ q.deficit then p.jacobian x * labeledBoundaryWeight G q x else 0

def complementaryBoundaryTail {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n h₀ a₀ k R : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∑ p : CarrierPattern k, patternBoundaryTail G p g n h₀ a₀ R x

lemma patternBoundaryTail_upper {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R : ℕ) (x : Fin k → ℝ)
    (hk : 1 ≤ k) (hs : 3 ≤ 2 * h₀ + a₀ + k) (hx : ∀ i, 0 ≤ x i) :
    patternBoundaryTail G p g n h₀ a₀ R x ≤
      ((1 + ∑ i, x i) ^ k * exp (∑ i, x i)) * patternTail G p g n h₀ a₀ R := by
  unfold patternBoundaryTail patternTail
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  by_cases hq : R + 1 ≤ q.deficit
  · simp only [ite_eq_left hq]
    calc
      _ ≤ p.jacobian x * (q.labeledWeight G * exp (∑ i, x i)) :=
        mul_le_mul_of_nonneg_left (labeledBoundaryWeight_upper G q x hk hs hx)
          (p.jacobian_nonneg x hx)
      _ ≤ (1 + ∑ i, x i) ^ k * (q.labeledWeight G * exp (∑ i, x i)) :=
        mul_le_mul_of_nonneg_right (p.jacobian_upper x hx)
          (mul_nonneg (q.labeledWeight_nonneg G) (exp_pos _).le)
      _ = _ := by ring
  · simp [hq]

lemma complementaryBoundaryTail_upper {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n h₀ a₀ k R : ℕ) (x : Fin k → ℝ)
    (hk : 1 ≤ k) (hs : 3 ≤ 2 * h₀ + a₀ + k) (hx : ∀ i, 0 ≤ x i) :
    complementaryBoundaryTail G g n h₀ a₀ k R x ≤
      ((1 + ∑ i, x i) ^ k * exp (∑ i, x i)) * complementaryVolumeTail G g n h₀ a₀ k R := by
  unfold complementaryBoundaryTail complementaryVolumeTail
  rw [mul_sum]
  exact sum_le_sum (fun p _ => patternBoundaryTail_upper G p g n h₀ a₀ R x hk hs hx)


end WP.V5.Spectral
