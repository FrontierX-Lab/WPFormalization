import Papers.WP.Proof.Spectral.Dense.CuspPenalty.UnorderedRootedCount

/-! Marked centres and their three original classes of complementary
components use the same physical cuff and cusp data after reordering. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ENNReal BigOperators

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical

variable {n r : ℕ} {D E : MulticurveCutData n r}
  (e : Equiv.Perm (Fin r)) (R : D.Gluing e.toEmbedding E)

local notation "V" => reindexPenaltyVertex e R

theorem reindex_planarOneBoundary (c j : Fin D.components) :
    j ∈ planarOneBoundary D c ↔ V j ∈ planarOneBoundary E (V c) := by
  simp only [planarOneBoundary,complementaryVertices,Finset.mem_filter,Finset.mem_erase,
    Finset.mem_univ,and_true,reindexPenaltyVertex_genus e R j,reindexPenaltyVertex_degree e R j,
    (V).injective.ne_iff]

theorem reindex_planarTwoBoundaries (c j : Fin D.components) :
    j ∈ planarTwoBoundaries D c ↔ V j ∈ planarTwoBoundaries E (V c) := by
  simp only [planarTwoBoundaries,complementaryVertices,Finset.mem_filter,Finset.mem_erase,
    Finset.mem_univ,and_true,reindexPenaltyVertex_genus e R j,reindexPenaltyVertex_degree e R j,
    (V).injective.ne_iff]

theorem reindex_positiveComplement (c j : Fin D.components) :
    j ∈ positiveComplement D c ↔ V j ∈ positiveComplement E (V c) := by
  simp only [positiveComplement,complementaryVertices,Finset.mem_sdiff,Finset.mem_erase,
    Finset.mem_univ,and_true,← reindex_planarOneBoundary e R c j,
    ← reindex_planarTwoBoundaries e R c j,(V).injective.ne_iff]

/-- The actual numbers of the three complementary types are invariants
of the marked cut. In particular, no choice between two possible centres
is imposed by choosing an ordering of its physical cuffs. -/
theorem reindex_penalty_branch_cards (c : Fin D.components) :
    (planarOneBoundary E (V c)).card = (planarOneBoundary D c).card ∧
      (planarTwoBoundaries E (V c)).card = (planarTwoBoundaries D c).card ∧
      (positiveComplement E (V c)).card = (positiveComplement D c).card := by
  have card_of (S : Finset (Fin D.components)) (U : Finset (Fin E.components))
      (h : ∀ j, j ∈ S ↔ V j ∈ U) : U.card = S.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr ((V).subtypeEquiv h).symm
  exact ⟨card_of _ _ (reindex_planarOneBoundary e R c),
    card_of _ _ (reindex_planarTwoBoundaries e R c),card_of _ _ (reindex_positiveComplement e R c)⟩

/-- All the actual central components in a specified R.6 three-type
sector, with the literal original cusp truncation. -/
def PenaltySectorRoots (D : MulticurveCutData n r) (h l v w : ℕ) (θ : ℝ) :=
  {c : Fin D.components // D.genus c = h ∧ (D.cuspSet {c}).card ≤ ⌊θ*(complexity h r:ℝ)⌋₊ ∧
    (∀ i : Fin r, ∃! j : Fin 2, D.edgeVertex (i,j)=c) ∧
      (planarOneBoundary D c).card = l ∧ (planarTwoBoundaries D c).card = v ∧
        (positiveComplement D c).card = w}

include e R in
theorem penalty_sector_root_card_reindex (h l v w : ℕ) (θ : ℝ) :
    Nat.card (PenaltySectorRoots E h l v w θ) = Nat.card (PenaltySectorRoots D h l v w θ) := by
  symm
  apply Nat.card_congr
  refine (V).subtypeEquiv ?_
  intro c
  have hc := reindex_penalty_branch_cards e R c
  simp only [reindexPenaltyVertex_genus e R c,reindexPenaltyVertex_cusps e R c,hc.1,
    hc.2.1,hc.2.2,reindexPenaltyVertex_root e R c]

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Physical unordered count in the paper's fixed three-complement-type
sector, with each distinguished centre counted separately. -/
def unorderedPenaltySectorCount {g : ℕ} (h l v w : ℕ) (θ L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  unorderedWeightedCutCount T (r:=r) X (fun D => Nat.card (PenaltySectorRoots D h l v w θ)) L

theorem unordered_penalty_sector_count_eq (RG : MulticurveRestrictionGeometry G H T)
    {g : ℕ} (h l v w : ℕ) (θ L : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    unorderedPenaltySectorCount T (r:=r) h l v w θ L X =
      (r.factorial : ℝ≥0∞)⁻¹ * ∑ o : T.Orbit g n r,
        (Nat.card (PenaltySectorRoots (T.cut o) h l v w θ) : ℝ≥0∞) *
          T.orbitSum o (WP.V5.CompetingCuts.sumLengthTest r L) X := by
  exact unordered_weighted_cut_count_eq T X RG (fun D => Nat.card (PenaltySectorRoots D h l v w θ))
    (fun e R => penalty_sector_root_card_reindex e R h l v w θ) L

theorem one_le_penalty_sector_count (RG : MulticurveRestrictionGeometry G H T)
    {g : ℕ} (h l v w : ℕ) (θ L : ℝ) (X : G.Moduli g n (fun _ => 0))
    (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (hf : T.orbitMem o X f)
    (c : PenaltySectorRoots (T.cut o) h l v w θ) (hL : (∑ i,H.length (f i)) ≤ L) :
    1 ≤ unorderedPenaltySectorCount T (r:=r) h l v w θ L X := by
  have hM : 0 < Nat.card (PenaltySectorRoots (T.cut o) h l v w θ) := by
    have hd : Finite (PenaltySectorRoots (T.cut o) h l v w θ) := by
      unfold PenaltySectorRoots
      infer_instance
    exact Nat.card_pos_iff.mpr ⟨⟨c⟩,hd⟩
  exact one_le_unordered_weighted_cut_count T X RG
    (fun D => Nat.card (PenaltySectorRoots D h l v w θ))
    (fun e R => penalty_sector_root_card_reindex e R h l v w θ) o f hf hM L hL

theorem unordered_penalty_sector_count_measurable (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) {g : ℕ} (h l v w : ℕ) (θ L : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      unorderedPenaltySectorCount T (r:=r) h l v w θ L X) := by
  exact unordered_weighted_cut_count_measurable T RG MI
    (fun D => Nat.card (PenaltySectorRoots D h l v w θ))
    (fun e R => penalty_sector_root_card_reindex e R h l v w θ) L

end WP.V5.DenseGeometry
