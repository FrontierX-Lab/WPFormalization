import Papers.WP.Proof.Local.SourceRootFunctional.SublinearTail
import Papers.WP.Proof.Spectral.Huang.Raw.CarrierEuler

/-! The literal Huang allocations, partitioned by their exterior genus
vectors. Each fiber is indexed by the same stable cusp antidiagonal as
the sublinear tail. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.RootFunctional

open Finset WP.External WP.V5.Task2.CriticalMoving
open scoped Classical BigOperators

universe u v

private def blockNumbering {k : ℕ} (p : WP.V5.Spectral.CarrierPattern k) :
    Fin p.blocks.card ≃ p.Block :=
  (finCongr (Fintype.card_coe p.blocks).symm).trans (Fintype.equivFin p.Block).symm

private def genusVector {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k} {g n h a : ℕ}
    (q : WP.V5.Spectral.ComplementaryAllocation p g n h a) : Fin p.blocks.card → ℕ :=
  q.genus ∘ blockNumbering p

private def numberedDegree {k : ℕ} (p : WP.V5.Spectral.CarrierPattern k) :
    Fin p.blocks.card → ℕ :=
  fun i => (blockNumbering p i).val.card

private def cuspVector {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k} {g n h a : ℕ}
    (q : WP.V5.Spectral.ComplementaryAllocation p g n h a) : Fin p.blocks.card →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (q.cusps ∘ blockNumbering p)

private theorem cuspVector_apply {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (i : Fin p.blocks.card) : cuspVector q i = q.cusps (blockNumbering p i) :=
  rfl

private theorem genusVector_budget {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q : WP.V5.Spectral.ComplementaryAllocation p g n h a) :
    (∑ i, genusVector q i) + h + k = g + p.pairs.card + p.blocks.card := by
  simp only [genusVector, Function.comp_apply]
  rw [(blockNumbering p).sum_comp q.genus]
  exact q.property.2.1

private theorem maximal_stable_root_exists {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (hlarge : h + k ≤ g) :
    ∃ r : Fin p.blocks.card,
      1 ≤ 2 * (genusVector q r : ℤ) - 2 + numberedDegree p r ∧
      (∀ i, 2 * (genusVector q i : ℤ) - 2 + numberedDegree p i ≤
        2 * (genusVector q r : ℤ) - 2 + numberedDegree p r) ∧
      ∀ i, 2 * (genusVector q i : ℤ) - 2 + numberedDegree p i =
        2 * (genusVector q r : ℤ) - 2 + numberedDegree p r → r ≤ i := by
  have hb := p.blocks_nonempty.card_pos
  let f (i : Fin p.blocks.card) : ℤ := 2 * (genusVector q i : ℤ) - 2 + numberedDegree p i
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (univ : Finset (Fin p.blocks.card)) f
    ⟨⟨0, hb⟩, mem_univ _⟩
  have hp : ∃ j, 0 < genusVector q j := by
    by_contra! hn
    have hsum : (∑ j, genusVector q j) = 0 := by
      simp_rw [fun j => Nat.eq_zero_of_le_zero (hn j), Finset.sum_const_zero]
    have hbudget := genusVector_budget q
    omega
  obtain ⟨j, hj⟩ := hp
  have hd : 1 ≤ numberedDegree p j := (p.block_nonempty (blockNumbering p j)).card_pos
  let ties := (univ : Finset (Fin p.blocks.card)).filter fun i => f i = f r
  have hTies : ties.Nonempty := ⟨r, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let first := ties.min' hTies
  have hFirst : f first = f r := (mem_filter.mp (Finset.min'_mem ties hTies)).2
  have h : 1 ≤ f j := by
    dsimp only [f]
    omega
  refine ⟨first, h.trans ((hr j (mem_univ j)).trans_eq hFirst.symm), ?_, ?_⟩
  · intro i
    exact (hr i (mem_univ i)).trans_eq hFirst.symm
  · intro i hi
    exact Finset.min'_le ties i (mem_filter.mpr ⟨mem_univ i, hi.trans hFirst⟩)

/-- Number a literal Huang allocation, choosing the earliest block among
those with the maximal topological index. Cusp labels play no role in
this root selection. -/
def numberedAllocation {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (hlarge : h + k ≤ g) (hstable : 1 ≤ 2 * h + a + k - 2) :
    ComplementaryAllocation where
  g := g
  n := n
  carrierGenus := h
  carrierCusps := a
  slots := k
  selfPairs := p.pairs.card
  blocks := p.blocks.card
  degree := numberedDegree p
  genus := genusVector q
  cusps := cuspVector q
  root := (maximal_stable_root_exists q hlarge).choose
  slots_pos := p.blocks_nonempty.card_pos.trans_le (WP.V5.Spectral.RawUpper.pattern_blocks_card_le p)
  degree_pos := fun i => (p.block_nonempty (blockNumbering p i)).card_pos
  slot_budget := by
    unfold numberedDegree
    rw [(blockNumbering p).sum_comp (fun B : p.Block => B.val.card), add_comm]
    exact WP.V5.Spectral.RawFollowup.slot_budget p
  genus_budget := by
    have hbudget := genusVector_budget q
    have hbudget' : (∑ i, (genusVector q i : ℤ)) + h + k =
        (g : ℤ) + p.pairs.card + p.blocks.card := by exact_mod_cast hbudget
    omega
  cusp_budget := by
    simp_rw [cuspVector_apply]
    rw [(blockNumbering p).sum_comp]
    exact q.property.1
  carrier_stable := by omega
  component_stable := by
    intro i
    have hi := q.property.2.2 (blockNumbering p i)
    change 3 ≤ 2 * q.genus (blockNumbering p i) + q.cusps (blockNumbering p i) +
      (blockNumbering p i).val.card at hi
    rw [cuspVector_apply]
    unfold genusVector numberedDegree
    dsimp only [Function.comp_apply]
    omega
  root_stable_before_cusps := (maximal_stable_root_exists q hlarge).choose_spec.1
  root_maximal := (maximal_stable_root_exists q hlarge).choose_spec.2.1

/-- The root used in the actual Appendix S truncation breaks a tie by
block order, even when another block has a larger full factorial index. -/
theorem numberedAllocation_root_first_of_tie {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (hlarge : h + k ≤ g) (hstable : 1 ≤ 2 * h + a + k - 2) :
    let D := numberedAllocation q hlarge hstable
    ∀ i, D.topologicalIndex i = D.topologicalIndex D.root → D.root ≤ i :=
  (maximal_stable_root_exists q hlarge).choose_spec.2.2

/-- Relabeling the cusps of the same exterior genus allocation cannot
change the root or the tie-breaking order. -/
theorem numberedAllocation_root_eq_of_genus_eq {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q q' : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (hlarge : h + k ≤ g) (hstable : 1 ≤ 2 * h + a + k - 2) (hgen : q.genus = q'.genus) :
    let D := numberedAllocation q hlarge hstable
    let D' := numberedAllocation q' hlarge hstable
    (D.root : Fin p.blocks.card) = (D'.root : Fin p.blocks.card) := by
  dsimp only
  let D := numberedAllocation q hlarge hstable
  let D' := numberedAllocation q' hlarge hstable
  have hValue (i : Fin p.blocks.card) : D.topologicalIndex i = D'.topologicalIndex i := by
    simp only [ComplementaryAllocation.topologicalIndex, D, D', numberedAllocation,
      genusVector, Function.comp_apply, hgen]
  have hSame : D.topologicalIndex D'.root = D.topologicalIndex D.root :=
    le_antisymm (D.root_maximal D'.root) (by
      rw [hValue, hValue]
      exact D'.root_maximal D.root)
  apply le_antisymm
  · exact numberedAllocation_root_first_of_tie q hlarge hstable _ hSame
  · apply numberedAllocation_root_first_of_tie q' hlarge hstable D.root
    rw [← hValue, ← hValue]
    exact hSame.symm

private def possibleGenusVectors {k : ℕ} (p : WP.V5.Spectral.CarrierPattern k)
    (g n h a : ℕ) : Finset (Fin p.blocks.card → ℕ) :=
  univ.image (genusVector (p := p) (g := g) (n := n) (h := h) (a := a))

private def genusWitness {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k} {g n h a : ℕ}
    (j : possibleGenusVectors p g n h a) : WP.V5.Spectral.ComplementaryAllocation p g n h a :=
  (mem_image.mp j.property).choose

private theorem genusWitness_spec {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k} {g n h a : ℕ}
    (j : possibleGenusVectors p g n h a) : genusVector (genusWitness j) = j.val :=
  (mem_image.mp j.property).choose_spec.2

private def stableLabels {b : ℕ} (genus degree : Fin b → ℕ) (n a : ℕ) :
    Finset (Fin b →₀ ℕ) :=
  (finsuppAntidiag univ (n - a)).filter (fun m => ∀ i, Stable (genus i) (degree i + m i))

private theorem cuspVector_mem_stableLabels {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q : WP.V5.Spectral.ComplementaryAllocation p g n h a) :
    cuspVector q ∈ stableLabels (genusVector q) (numberedDegree p) n a := by
  apply mem_filter.mpr
  refine ⟨mem_finsuppAntidiag.mpr ⟨?_, subset_univ _⟩, ?_⟩
  · have h : (∑ i, cuspVector q i) + a = n := by
      simp_rw [cuspVector_apply]
      rw [(blockNumbering p).sum_comp q.cusps]
      exact q.property.1
    change (∑ i : Fin p.blocks.card, cuspVector q i) = n - a
    omega
  · intro i
    simp only [Stable, genusVector, numberedDegree, Function.comp_apply, cuspVector_apply]
    have hi := q.property.2.2 (blockNumbering p i)
    change 3 ≤ 2 * q.genus (blockNumbering p i) + q.cusps (blockNumbering p i) +
      (blockNumbering p i).val.card at hi
    omega

private def labelAllocation {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q₀ : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (m : Fin p.blocks.card →₀ ℕ) (hm : m ∈ stableLabels (genusVector q₀) (numberedDegree p) n a) :
    WP.V5.Spectral.ComplementaryAllocation p g n h a := by
  let cusps : p.Block → ℕ := fun B => m ((blockNumbering p).symm B)
  have hs := mem_filter.mp hm
  refine ⟨(q₀.genus, cusps), ?_, q₀.property.2.1, ?_⟩
  · have ha : a ≤ n := by
      have h := q₀.property.1
      change (∑ B : p.Block, q₀.cusps B) + a = n at h
      omega
    have hsum := (mem_finsuppAntidiag.mp hs.1).1
    change (∑ i : Fin p.blocks.card, m i) = n-a at hsum
    change (∑ B, m ((blockNumbering p).symm B)) + a = n
    rw [(blockNumbering p).symm.sum_comp (fun i => m i), hsum, Nat.sub_add_cancel ha]
  · intro B
    have hlocal := hs.2 ((blockNumbering p).symm B)
    simp only [genusVector, numberedDegree, Function.comp_apply, Equiv.apply_symm_apply, Stable] at hlocal
    change 3 ≤ 2 * q₀.genus B + cusps B + B.val.card
    dsimp only [cusps]
    omega

private theorem labelAllocation_genusVector {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q₀ : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (m : Fin p.blocks.card →₀ ℕ) (hm : m ∈ stableLabels (genusVector q₀) (numberedDegree p) n a) :
    genusVector (labelAllocation q₀ m hm) = genusVector q₀ :=
  rfl

private theorem cuspVector_labelAllocation {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q₀ : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (m : Fin p.blocks.card →₀ ℕ) (hm : m ∈ stableLabels (genusVector q₀) (numberedDegree p) n a) :
    cuspVector (labelAllocation q₀ m hm) = m := by
  apply Finsupp.ext
  intro i
  rw [cuspVector_apply]
  change m ((blockNumbering p).symm (blockNumbering p i)) = m i
  rw [(blockNumbering p).symm_apply_apply]

private theorem allocation_eq_of_vectors {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q q' : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (hg : genusVector q = genusVector q') (hn : cuspVector q = cuspVector q') : q = q' := by
  apply Subtype.ext
  apply Prod.ext
  · funext B
    obtain ⟨i, rfl⟩ := (blockNumbering p).surjective B
    exact congrFun hg i
  · funext B
    obtain ⟨i, rfl⟩ := (blockNumbering p).surjective B
    change q.cusps (blockNumbering p i) = q'.cusps (blockNumbering p i)
    simpa only [cuspVector_apply] using congrArg (fun m : Fin p.blocks.card →₀ ℕ => m i) hn

private theorem labelledDeficit_eq_huang {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q₀ q : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (hlarge : h+k ≤ g) (hstable : 1 ≤ 2*h+a+k-2) (hgen : genusVector q₀ = genusVector q) :
    labelledDeficit (numberedAllocation q₀ hlarge hstable) (cuspVector q) = (q.deficit : ℤ) := by
  let D := numberedAllocation q₀ hlarge hstable
  let index (i : Fin p.blocks.card) : ℤ := D.topologicalIndex i + (cuspVector q i : ℤ) - 1
  have hindex (i : Fin p.blocks.card) : index i = (q.factorialIndex (blockNumbering p i) : ℤ) := by
    have hi := q.property.2.2 (blockNumbering p i)
    change 3 ≤ 2 * q.genus (blockNumbering p i) + q.cusps (blockNumbering p i) +
      (blockNumbering p i).val.card at hi
    have hg : genusVector q₀ i = q.genus (blockNumbering p i) := congrFun hgen i
    change 2*(genusVector q₀ i : ℤ)-2+numberedDegree p i+(cuspVector q i : ℤ)-1 =
      (↑(2 * q.genus (blockNumbering p i) + q.cusps (blockNumbering p i) +
        (blockNumbering p i).val.card - 3) : ℤ)
    rw [hg, cuspVector_apply]
    unfold numberedDegree
    omega
  have hmax : (univ.image index).max' ⟨index D.root, mem_image.mpr ⟨D.root, mem_univ _, rfl⟩⟩ =
      (↑(univ.sup q.factorialIndex) : ℤ) := by
    apply le_antisymm
    · apply max'_le
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      rw [hindex]
      exact_mod_cast (le_sup (s := (univ : Finset p.Block)) (f := q.factorialIndex) (mem_univ (blockNumbering p i)))
    · obtain ⟨B, _, heq⟩ := Finset.exists_mem_eq_sup univ univ_nonempty q.factorialIndex
      rw [heq]
      obtain ⟨i, rfl⟩ := (blockNumbering p).surjective B
      rw [← hindex]
      exact le_max' _ _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have hraw := WP.V5.Spectral.RawFollowup.complementary_factorial_budget q
    (by omega : 3 ≤ 2*h+a+k)
  have hcarrier : 1 ≤ WP.V5.Spectral.carrierComplexity h a k := by
    unfold WP.V5.Spectral.carrierComplexity
    exact hstable
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hs : univ.sup q.factorialIndex ≤ ∑ B, q.factorialIndex B := by
    apply Finset.sup_le
    exact fun B hB => single_le_sum (fun C _ => Nat.zero_le (q.factorialIndex C)) hB
  have hn := q.property.1
  change (∑ B, q.cusps B) + a = n at hn
  change 2 * (g : ℤ) + n - 3 -
    (univ.image index).max' ⟨index D.root, mem_image.mpr ⟨D.root, mem_univ _, rfl⟩⟩ =
      (q.deficit : ℤ)
  rw [hmax]
  unfold WP.V5.Spectral.ComplementaryAllocation.deficit
  omega

private def numberedWeight (D : ComplementaryAllocation) (m : Fin D.blocks →₀ ℕ)
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) : ℝ :=
  ((D.n.factorial : ℝ) / ((D.carrierCusps.factorial : ℝ) * ∏ i, ((m i).factorial : ℝ))) *
    (cuspVolume G D.carrierGenus (D.carrierCusps + D.slots) *
      ∏ i, cuspVolume G (D.genus i) (D.degree i + m i)) / cuspVolume G D.g D.n

private theorem numberedWeight_eq {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q₀ q : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (hlarge : h+k ≤ g) (hstable : 1 ≤ 2*h+a+k-2) (hgen : genusVector q₀ = genusVector q)
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) :
    numberedWeight (numberedAllocation q₀ hlarge hstable) (cuspVector q) P G = q.labeledWeight G := by
  have hCusp : (∏ i, ((cuspVector q i).factorial : ℝ)) =
      ∏ B : p.Block, ((q.cusps B).factorial : ℝ) := by
    simp_rw [cuspVector_apply]
    exact (blockNumbering p).prod_comp (fun B => ((q.cusps B).factorial : ℝ))
  have hVolume : (∏ i, cuspVolume G (genusVector q₀ i) (numberedDegree p i + cuspVector q i)) =
      ∏ B : p.Block, cuspVolume G (q.genus B) (q.cusps B + B.val.card) := by
    rw [hgen]
    simp only [genusVector, numberedDegree, Function.comp_apply, cuspVector_apply, add_comm]
    exact (blockNumbering p).prod_comp (fun B =>
      cuspVolume G (q.genus B) (B.val.card + q.cusps B))
  unfold numberedWeight WP.V5.Spectral.ComplementaryAllocation.labeledWeight
  change (n.factorial : ℝ) / ((a.factorial : ℝ) * ∏ i, ((cuspVector q i).factorial : ℝ)) *
      (cuspVolume G h (a+k) *
        ∏ i, cuspVolume G (genusVector q₀ i) (numberedDegree p i + cuspVector q i)) /
        cuspVolume G g n = _
  rw [hCusp, hVolume, Nat.cast_prod]

private theorem tail_eq_stableLabels (D : ComplementaryAllocation) (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (r : ℕ) :
    sublinearTailWeight D P G r =
      ∑ m ∈ stableLabels D.genus D.degree D.n D.carrierCusps,
        if (r : ℤ) ≤ labelledDeficit D m then numberedWeight D m P G else 0 := by
  unfold sublinearTailWeight stableLabels
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hs : ∀ i, Stable (D.genus i) (D.degree i + m i)
  · simp [hs, numberedWeight]
  · simp [hs]

private theorem single_genus_fiber_eq {k : ℕ} {p : WP.V5.Spectral.CarrierPattern k}
    {g n h a : ℕ} (q₀ : WP.V5.Spectral.ComplementaryAllocation p g n h a)
    (hlarge : h+k ≤ g) (hstable : 1 ≤ 2*h+a+k-2)
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (r : ℕ) :
    (∑ q ∈ univ.filter (fun q : WP.V5.Spectral.ComplementaryAllocation p g n h a =>
        genusVector q = genusVector q₀), if r ≤ q.deficit then q.labeledWeight G else 0) =
      sublinearTailWeight (numberedAllocation q₀ hlarge hstable) P G r := by
  rw [tail_eq_stableLabels]
  change (∑ q ∈ univ.filter (fun q : WP.V5.Spectral.ComplementaryAllocation p g n h a =>
      genusVector q = genusVector q₀), if r ≤ q.deficit then q.labeledWeight G else 0) =
      ∑ m ∈ stableLabels (genusVector q₀) (numberedDegree p) n a,
        if (r : ℤ) ≤ labelledDeficit (numberedAllocation q₀ hlarge hstable) m
        then numberedWeight (numberedAllocation q₀ hlarge hstable) m P G else 0
  apply sum_bij (fun q _ => cuspVector q)
  · intro q hq
    have hg := (mem_filter.mp hq).2
    rw [← hg]
    exact cuspVector_mem_stableLabels q
  · intro q hq q' hq' heq
    exact allocation_eq_of_vectors q q' ((mem_filter.mp hq).2.trans (mem_filter.mp hq').2.symm) heq
  · intro m hm
    exact ⟨labelAllocation q₀ m hm,
      mem_filter.mpr ⟨mem_univ _, labelAllocation_genusVector q₀ m hm⟩,
      cuspVector_labelAllocation q₀ m hm⟩
  · intro q hq
    have hg := (mem_filter.mp hq).2.symm
    rw [labelledDeficit_eq_huang q₀ q hlarge hstable hg, numberedWeight_eq q₀ q hlarge hstable hg P G]
    simp only [Int.ofNat_le]

/-- The original Huang tail is the stable cusp-label sum over distinct genus
profiles, with its actual weights and cutoff. At threshold zero the same
reindexing gives the unfiltered original sum. -/
theorem huang_pattern_genus_fibers {k : ℕ} (p : WP.V5.Spectral.CarrierPattern k)
    (g n h a : ℕ) (hlarge : h + k ≤ g) (hstable : 1 ≤ 2 * h + a + k - 2) :
    ∃ (s : Finset (Fin p.blocks.card → ℕ)) (degree : Fin p.blocks.card → ℕ)
      (data : s → ComplementaryAllocation) (hb : ∀ i, (data i).blocks = p.blocks.card),
      (∀ i j, (data i).genus (Fin.cast (hb i).symm j) = i.val j) ∧
      (∀ i j, (data i).degree (Fin.cast (hb i).symm j) = degree j) ∧
      (∀ i, ((data i).g, (data i).n, (data i).carrierGenus, (data i).carrierCusps,
        (data i).slots, (data i).selfPairs) = (g, n, h, a, k, p.pairs.card)) ∧
      (∀ (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (R : ℕ),
        WP.V5.Spectral.patternTail G p g n h a R =
          ∑ i ∈ s.attach, sublinearTailWeight (data i) P G (R+1)) ∧
      (∀ (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P),
        (∑ q : WP.V5.Spectral.ComplementaryAllocation p g n h a, q.labeledWeight G) =
          ∑ i ∈ s.attach, sublinearTailWeight (data i) P G 0) := by
  let s := possibleGenusVectors p g n h a
  let data (i : s) := numberedAllocation (genusWitness i) hlarge hstable
  have hgen (i : s) (j : Fin p.blocks.card) : (data i).genus j = i.val j :=
    congrFun (genusWitness_spec i) j
  have hgrouped (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (r : ℕ) :
      (∑ q : WP.V5.Spectral.ComplementaryAllocation p g n h a,
        if r ≤ q.deficit then q.labeledWeight G else 0) =
          ∑ i ∈ s.attach, sublinearTailWeight (data i) P G r := by
    let W (q : WP.V5.Spectral.ComplementaryAllocation p g n h a) :=
      if r ≤ q.deficit then q.labeledWeight G else 0
    calc
      _ = ∑ j ∈ s, ∑ q ∈ univ.filter (fun q => genusVector q = j), W q :=
        (sum_fiberwise_of_maps_to (g := genusVector)
          (fun q _ => mem_image.mpr ⟨q, mem_univ _, rfl⟩) W).symm
      _ = ∑ j ∈ s.attach, ∑ q ∈ univ.filter (fun q => genusVector q = j.val), W q :=
        (sum_attach s (fun j => ∑ q ∈ univ.filter (fun q => genusVector q = j), W q)).symm
      _ = _ := by
        apply sum_congr rfl
        intro j _
        rw [← genusWitness_spec j]
        exact single_genus_fiber_eq (genusWitness j) hlarge hstable P G r
  refine ⟨s, numberedDegree p, data, fun _ => rfl, hgen, fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro P G R
    exact hgrouped P G (R+1)
  · intro P G
    simpa only [Nat.zero_le, ite_true] using hgrouped P G 0

end WP.V5.RootFunctional
