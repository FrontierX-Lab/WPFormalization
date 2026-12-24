import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverNestedMean
import Papers.WP.Proof.RandomGeometry.GeneralPlanarMomentDecomposition
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Combinatorial

/-! The exact original two-cap partition at the cubic crossover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.RootLeafIsolation

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

/-- A connected two-waist descriptor with no strict nesting has the
original disjoint-star shape. The criterion is independent of how the
descriptor is obtained from the physical tuple. -/
theorem crossover_catalogue_star_of_incomparable_sides (hg : 1 ≤ g)
    (o : T.Orbit g n 2) (F : Fin 2 → Finset (Fin n)) (hF : ∀ i, (T.cut o).PlanarSide i (F i))
    (hfree : ¬ (F 0 ⊂ F 1 ∨ F 1 ⊂ F 0)) :
    ∃ f, Nonempty ((generalPlanarStarCut g n 2 (fun i => (F i).card) f).Isomorphism (T.cut o)) := by
  let D := T.cut o
  choose U hSide hGenus hLabel using hF
  have hCuts (i : Fin 2) : ∃ V, D.IsSide i V := ⟨U i,hSide i⟩
  obtain ⟨root,hRoot,hZero⟩ := exists_unique_genus_root D hg (T.cut_connected o)
    (T.cut_euler o) (fun i => ⟨U i,hSide i,hGenus i⟩)
  have hAway (i : Fin 2) : root ∉ U i :=
    root_not_mem_planar_side D (T.cut_connected o) hCuts root (by omega) i _ (hSide i) (hGenus i)
  have hParent (i : Fin 2) : parentEnd D U i = root := by
    refine (root_leaf_of_no_nested_cusp_side D (T.cut_connected o) U hSide hGenus
      (T.cut_stable o) root hAway i ?_).2
    intro j hji
    rw [hLabel i,hLabel j]
    fin_cases i <;> fin_cases j
    · exact (hji rfl).elim
    · exact fun h => hfree h.symm
    · exact hfree
    · exact (hji rfl).elim
  have hDegree : rootDegree D root = 2 := by
    have hEdges : rootEdges D root = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases parent_child_endpoints D U i with h | h
      · exact .inl (h.1.trans (hParent i))
      · exact .inr (h.1.trans (hParent i))
    simp [rootDegree,hEdges]
  obtain ⟨f,hf⟩ := exists_generalPlanarStar_iso D hg _ (T.cut_connected o) (T.cut_euler o)
    (fun i => ⟨F i,⟨U i,hSide i,hGenus i,hLabel i⟩,rfl⟩) root hRoot hZero hDegree
  exact ⟨f,hf⟩

private theorem pair_star_of_incomparable_labels (C : CollarGeometry G H T) (hg : 1 ≤ g)
    (X : G.Moduli g n (fun _ => 0))
    (γ : Fin 2 → H.Primitive g n X) (hγ : Function.Injective γ)
    (S : Fin 2 → Finset (Fin n)) (hS : ∀ i, H.planarSide (γ i) = some (S i))
    (L : ℝ) (hL : L < 2 * Real.arsinh 1) (hLength : ∀ i, H.length (γ i) ≤ L)
    (hfree : ¬ (S 0 ⊂ S 1 ∨ S 1 ⊂ S 0)) :
    ∃ o : GeneralPlanarStarOrbit T g n 2 (fun i => (S i).card), T.orbitMem o.val X γ := by
  classical
  have hs (i : Fin 2) : H.simple (γ i) := H.planar_simple _ _ (hS i)
  have hd (i j : Fin 2) (hij : i ≠ j) : T.disjoint (γ i) (γ j) :=
    C.shortSimple_disjoint _ _ (hγ.ne hij) (hs i) (hs j)
      ((hLength i).trans_lt hL) ((hLength j).trans_lt hL)
  obtain ⟨o, ho, _⟩ := T.orbit_partition X γ hγ hs hd
  have hplanar (i : Fin 2) : (T.cut o).PlanarSide i (S i) :=
    (T.planarSide_iff o X γ ho hg i (S i)).mp (hS i)
  exact ⟨⟨o,crossover_catalogue_star_of_incomparable_sides T hg o S hplanar hfree⟩,ho⟩

private theorem star_pair_planar_labels (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (k : Fin 2 → ℕ) (o : GeneralPlanarStarOrbit T g n 2 k)
    (γ : Fin 2 → H.Primitive g n X) (hγ : T.orbitMem o.val X γ) :
    ∃ S : Fin 2 → Finset (Fin n), (∀ i, H.planarSide (γ i) = some (S i)) ∧
      (∀ i, (S i).card = k i) ∧ Disjoint (S 0) (S 1) := by
  let f := generalPlanarOrbitLabel T o
  refine ⟨f.labelSet, ?_, f.labelSet_card, f.labelSet_disjoint (by decide)⟩
  intro i
  exact (T.planarSide_iff o.val X γ hγ hg i (f.labelSet i)).mpr
    (((generalPlanarOrbitLabelIso T o).planarSide i (f.labelSet i)).mp
      (generalPlanarStarCut_planarSide g n 2 k f i))

/-- Actual ordered pairs of cap waists whose cut-off planar sides have
disjoint cusp labels. At the collar cutoff this is the actual star sector. -/
def originalCrossoverDisjointPairs (X : G.Moduli g n (fun _ => 0)) :
    Finset (H.Primitive g n X × H.Primitive g n X) :=
  (originalCrossoverCaps (H:=H) X).offDiag.filter fun q =>
    ∃ S₀ S₁ : Finset (Fin n), H.planarSide q.1 = some S₀ ∧ H.planarSide q.2 = some S₁ ∧ Disjoint S₀ S₁

private lemma original_crossover_cap_side (X : G.Moduli g n (fun _ => 0))
    (γ : H.Primitive g n X) (hγ : γ ∈ originalCrossoverCaps (H:=H) X) :
    ∃ (j : ↥(crossoverCapBand g)) (S : Finset (Fin n)),
      H.planarSide γ = some S ∧ S.card = j.val + 2 ∧ H.length γ ≤ crossoverCapLength g := by
  obtain ⟨j,hj,hshort⟩ := Finset.mem_biUnion.mp hγ
  obtain ⟨hL,S,hS,hcard⟩ := (H.mem_shortPlanar X (j+2) (crossoverCapLength g) γ).mp hshort
  exact ⟨⟨j,hj⟩,S,hS,hcard,hL⟩

private lemma not_nested_of_disjoint_labels {S₀ S₁ : Finset (Fin n)}
    (hS : Disjoint S₀ S₁) (h₀ : 0 < S₀.card) (h₁ : 0 < S₁.card) :
    ¬ (S₀ ⊂ S₁ ∨ S₁ ⊂ S₀) := by
  rintro (hn | hn)
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp h₀
    exact Finset.disjoint_left.mp hS ha ((Finset.ssubset_iff_subset_ne.mp hn).1 ha)
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp h₁
    exact Finset.disjoint_left.mp hS ((Finset.ssubset_iff_subset_ne.mp hn).1 ha) ha

/-- The literal disjoint-sector count equals the ordered two-cap star sum.
The equivalence keeps both the original primitive waist order and each
waist's physical cusp count. -/
theorem original_crossover_disjoint_pairs_card_eq_star_sum
    (C : CollarGeometry G H T) (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (hL : crossoverCapLength g < 2 * Real.arsinh 1) :
    ((originalCrossoverDisjointPairs (H:=H) X).card : ℝ≥0∞) =
      ∑ j : Fin 2 → ↥(crossoverCapBand g),
        generalPlanarStarWindowSum T g n 2 (fun i => (j i).val + 2)
          (pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g))) X := by
  classical
  let D := originalCrossoverDisjointPairs (H:=H) X
  let J := Fin 2 → ↥(crossoverCapBand g)
  let k (j : J) (i : Fin 2) := (j i).val + 2
  let O (j : J) := GeneralPlanarStarOrbit T g n 2 (k j)
  let Short (j : J) (o : O j) :=
    {γ : Fin 2 → H.Primitive g n X // T.orbitMem o.val X γ ∧
      ∀ i, H.length (γ i) ≤ crossoverCapLength g}
  let Ω := Σ j : J, Σ o : O j, Short j o
  let f : Ω → ↥D := fun ⟨j,o,γ⟩ => ⟨(γ.val 0, γ.val 1), by
    obtain ⟨S,hS,hCard,hDisj⟩ := star_pair_planar_labels T hg X (k j) o γ.val γ.property.1
    have hm (i : Fin 2) : γ.val i ∈ originalCrossoverCaps (H:=H) X :=
      Finset.mem_biUnion.mpr ⟨(j i).val, (j i).property,
        (H.mem_shortPlanar X _ _ _).mpr ⟨γ.property.2 i, S i, hS i, hCard i⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hm 0,hm 1,
      (T.orbit_injective o.val X γ.val γ.property.1).ne (by decide)⟩,
      S 0,S 1,hS 0,hS 1,hDisj⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨a,o,γ⟩ ⟨b,p,δ⟩ he
    have hp : (γ.val 0, γ.val 1) = (δ.val 0, δ.val 1) := congrArg Subtype.val he
    have ha : γ.val = δ.val := by
      funext i
      fin_cases i
      · exact congrArg Prod.fst hp
      · exact congrArg Prod.snd hp
    obtain ⟨S,hS,hSCard,_⟩ := star_pair_planar_labels T hg X (k a) o γ.val γ.property.1
    obtain ⟨U,hU,hUCard,_⟩ := star_pair_planar_labels T hg X (k b) p δ.val δ.property.1
    have hab : a = b := by
      funext i
      apply Subtype.ext
      have hs : S i = U i := by rw [ha] at hS; exact Option.some.inj ((hS i).symm.trans (hU i))
      have hCard : k a i = k b i := (hSCard i).symm.trans ((congrArg Finset.card hs).trans (hUCard i))
      exact Nat.add_right_cancel hCard
    subst b
    have hop : o = p := Subtype.ext (orbitMem_unique T o.val p.val X γ.val γ.property.1
      (ha ▸ δ.property.1))
    subst p
    exact congrArg (fun v : Short a o => (⟨a,o,v⟩ : Ω)) (Subtype.ext ha)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a,b⟩, hq⟩
    obtain ⟨hOff,S₀,S₁,hS₀,hS₁,hDisj⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hOff
    obtain ⟨j₀,V₀,hV₀,hCard₀,hL₀⟩ := original_crossover_cap_side X a ha
    obtain ⟨j₁,V₁,hV₁,hCard₁,hL₁⟩ := original_crossover_cap_side X b hb
    have hv₀ := Option.some.inj (hV₀.symm.trans hS₀)
    have hv₁ := Option.some.inj (hV₁.symm.trans hS₁)
    subst V₀
    subst V₁
    let γ : Fin 2 → H.Primitive g n X := ![a,b]
    let j : J := ![j₀,j₁]
    let S : Fin 2 → Finset (Fin n) := ![S₀,S₁]
    have hγ : Function.Injective γ := by
      intro i₀ i₁ he
      fin_cases i₀ <;> fin_cases i₁ <;> simp_all [γ]
    have hS (i : Fin 2) : H.planarSide (γ i) = some (S i) := by
      fin_cases i <;> assumption
    have hl (i : Fin 2) : H.length (γ i) ≤ crossoverCapLength g := by
      fin_cases i <;> assumption
    have hfree : ¬ (S 0 ⊂ S 1 ∨ S 1 ⊂ S 0) :=
      not_nested_of_disjoint_labels hDisj
        (lt_of_lt_of_le (by decide) (H.planar_stable a S₀ hS₀))
        (lt_of_lt_of_le (by decide) (H.planar_stable b S₁ hS₁))
    obtain ⟨o,ho⟩ := pair_star_of_incomparable_labels T C hg X γ hγ S hS _ hL hl hfree
    have hk : k j = (fun i => (S i).card) := by
      funext i
      fin_cases i
      · exact hCard₀.symm
      · exact hCard₁.symm
    let o' : O j := ⟨o.val, by rw [hk]; exact o.property⟩
    exact ⟨⟨j,o',⟨γ,ho,hl⟩⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hSupport (x : Fin 2 → ℝ) (h : ¬ ∀ i, x i ≤ crossoverCapLength g) :
      pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g)) x = 0 := by
    apply pantsWindowTest_support _ (crossoverCapLength g) (fun _ => Ioc_subset_Icc_self)
    exact h
  calc
    (D.card : ℝ≥0∞) = ∑' _ : ↥D, (1 : ℝ≥0∞) := by simp [tsum_fintype]
    _ = ∑' _ : Ω, (1 : ℝ≥0∞) := (e.tsum_eq (fun _ => (1 : ℝ≥0∞))).symm
    _ = _ := by
      rw [ENNReal.tsum_sigma', tsum_fintype]
      apply Finset.sum_congr rfl
      intro j _
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro o
      change _ = T.orbitSum o.val (pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g))) X
      have hCut := generalPlanarOrbitShort_weighted_sum T
        (generalPlanarStarOrbitEmbedding T g n 2 (k j) o) X _ _ hSupport
      change T.orbitSum o.val (pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g))) X =
        ∑' γ : Short j o, pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g))
          (fun i => H.length (γ.val i)) at hCut
      rw [hCut]
      apply tsum_congr
      intro γ
      exact (ite_eq_left (fun i => ⟨H.length_pos (γ.val i), γ.property.2 i⟩)).symm


/-- The short actual two-cap cut is either the disjoint star or has
strictly nested planar sides in one of the two waist orders. -/
theorem original_crossover_pair_mem_disjoint_or_nested
    (C : CollarGeometry G H T) (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (hL : crossoverCapLength g < 2 * Real.arsinh 1)
    (q : H.Primitive g n X × H.Primitive g n X)
    (hq : q ∈ (originalCrossoverCaps (H:=H) X).offDiag) :
    q ∈ originalCrossoverDisjointPairs (H:=H) X ∨
      q ∈ originalCrossoverNestedPairs (H:=H) X ∨
      q.swap ∈ originalCrossoverNestedPairs (H:=H) X := by
  classical
  rcases q with ⟨a,b⟩
  obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hq
  obtain ⟨_,S₀,hS₀,_,hL₀⟩ := original_crossover_cap_side X a ha
  obtain ⟨_,S₁,hS₁,_,hL₁⟩ := original_crossover_cap_side X b hb
  by_cases hn₀ : S₁ ⊂ S₀
  · exact Or.inr (Or.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩,S₀,S₁,hS₀,hS₁,hn₀⟩))
  by_cases hn₁ : S₀ ⊂ S₁
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hb,ha⟩,S₁,S₀,hS₁,hS₀,hn₁⟩))
  let γ : Fin 2 → H.Primitive g n X := ![a,b]
  let S : Fin 2 → Finset (Fin n) := ![S₀,S₁]
  have hγ : Function.Injective γ := by
    intro i₀ i₁ he
    fin_cases i₀ <;> fin_cases i₁ <;> simp_all [γ]
  have hs (i : Fin 2) : H.planarSide (γ i) = some (S i) := by
    fin_cases i <;> assumption
  have hl (i : Fin 2) : H.length (γ i) ≤ crossoverCapLength g := by
    fin_cases i <;> assumption
  obtain ⟨o,ho⟩ := pair_star_of_incomparable_labels T C hg X γ hγ S hs _ hL hl
    (fun h => h.elim hn₁ hn₀)
  obtain ⟨U,hU,_,hd⟩ := star_pair_planar_labels T hg X _ o γ ho
  have hV₀ : U 0 = S₀ := Option.some.inj ((hU 0).symm.trans hS₀)
  have hV₁ : U 1 = S₁ := Option.some.inj ((hU 1).symm.trans hS₁)
  rw [hV₀,hV₁] at hd
  exact Or.inl (Finset.mem_filter.mpr ⟨hq,S₀,S₁,hS₀,hS₁,hd⟩)

/-- Every ordered pair of distinct eligible waists is counted once, as a
disjoint pair or in one of the two strict nesting orientations. -/
theorem original_crossover_pair_card_partition
    (C : CollarGeometry G H T) (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (hL : crossoverCapLength g < 2 * Real.arsinh 1) :
    let Z := originalCrossoverCapCount H X
    Z * (Z - 1) = (originalCrossoverDisjointPairs (H:=H) X).card +
      2 * (originalCrossoverNestedPairs (H:=H) X).card := by
  classical
  intro Z
  let caps := originalCrossoverCaps (H:=H) X
  let A := caps.offDiag
  let D := originalCrossoverDisjointPairs (H:=H) X
  let N := originalCrossoverNestedPairs (H:=H) X
  let flip : H.Primitive g n X × H.Primitive g n X ↪ _ :=
    (Equiv.prodComm _ _).toEmbedding
  let R := N.map flip
  have hRev (q : H.Primitive g n X × H.Primitive g n X) : q ∈ R ↔ q.swap ∈ N := by
    constructor
    · intro h
      obtain ⟨p,hp,he⟩ := Finset.mem_map.mp h
      change p.swap = q at he
      simpa only [← he,Prod.swap_swap] using hp
    · intro h
      exact Finset.mem_map.mpr ⟨q.swap,h,Prod.swap_swap q⟩
  have hNA : N ⊆ A := by
    intro q hq
    obtain ⟨hPair,S₀,S₁,hS₀,hS₁,hStrict⟩ := Finset.mem_filter.mp hq
    obtain ⟨h₀,h₁⟩ := Finset.mem_product.mp hPair
    refine Finset.mem_offDiag.mpr ⟨h₀,h₁,?_⟩
    intro he
    rw [he,hS₁] at hS₀
    exact (Finset.ssubset_iff_subset_ne.mp hStrict).2 (Option.some.inj hS₀)
  have hRA : R ⊆ A := by
    intro q hq
    obtain ⟨h₁,h₀,hne⟩ := Finset.mem_offDiag.mp (hNA ((hRev q).mp hq))
    exact Finset.mem_offDiag.mpr ⟨h₀,h₁,hne.symm⟩
  have hDA : D ⊆ A := Finset.filter_subset _ _
  have hDN : Disjoint D N := by
    apply Finset.disjoint_left.mpr
    intro q hD hN
    obtain ⟨_,S₀,S₁,hS₀,hS₁,hDisj⟩ := Finset.mem_filter.mp hD
    obtain ⟨_,V₀,V₁,hV₀,hV₁,hn⟩ := Finset.mem_filter.mp hN
    have hv₀ := Option.some.inj (hV₀.symm.trans hS₀)
    have hv₁ := Option.some.inj (hV₁.symm.trans hS₁)
    subst V₀
    subst V₁
    have h₀ := H.planar_stable _ _ hS₀
    have h₁ := H.planar_stable _ _ hS₁
    exact not_nested_of_disjoint_labels hDisj (by omega) (by omega) (.inr hn)
  have hDR : Disjoint D R := by
    apply Finset.disjoint_left.mpr
    intro q hD hR
    obtain ⟨hA,S₀,S₁,hS₀,hS₁,hDisj⟩ := Finset.mem_filter.mp hD
    obtain ⟨h₀,h₁,hne⟩ := Finset.mem_offDiag.mp hA
    have hD' : q.swap ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨h₁,h₀,hne.symm⟩,S₁,S₀,hS₁,hS₀,hDisj.symm⟩
    exact Finset.disjoint_left.mp hDN hD' ((hRev q).mp hR)
  have hNR : Disjoint N R := by
    apply Finset.disjoint_left.mpr
    intro q hN hR
    obtain ⟨_,S₀,S₁,hS₀,hS₁,h⟩ := Finset.mem_filter.mp hN
    obtain ⟨_,V₁,V₀,hV₁,hV₀,hs⟩ := Finset.mem_filter.mp ((hRev q).mp hR)
    have hv₀ := Option.some.inj (hV₀.symm.trans hS₀)
    have hv₁ := Option.some.inj (hV₁.symm.trans hS₁)
    subst V₀
    subst V₁
    exact (ne_of_lt h) ((Finset.ssubset_iff_subset_ne.mp h).1.antisymm
      (Finset.ssubset_iff_subset_ne.mp hs).1)
  have hCover : A = D ∪ N ∪ R := by
    apply Finset.Subset.antisymm ?_ (Finset.union_subset (Finset.union_subset hDA hNA) hRA)
    intro q hq
    rcases original_crossover_pair_mem_disjoint_or_nested T C hg X hL q hq with hd | hn | hr
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hd)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hn)
    · exact Finset.mem_union_right _ ((hRev q).mpr hr)
  have hCard := congrArg Finset.card hCover
  change (caps.offDiag).card = (D ∪ N ∪ R).card at hCard
  rw [Finset.offDiag_card, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDR,hNR⟩),
    Finset.card_union_of_disjoint hDN, show R.card = N.card from Finset.card_map flip,
    original_crossover_caps_card] at hCard
  change Z * Z - Z = D.card + N.card + N.card at hCard
  change Z * (Z - 1) = D.card + 2 * N.card
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,hCard]
  omega

/-- The exact finite second factorial count needed in (P.4), as an ordered
star sum with the two possible strict nesting directions counted separately. -/
theorem original_crossover_factorial_eq_star_add_nested
    (C : CollarGeometry G H T) (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (hL : crossoverCapLength g < 2 * Real.arsinh 1) :
    let Z := originalCrossoverCapCount H X
    ((Z * (Z - 1) : ℕ) : ℝ≥0∞) =
      (∑ j : Fin 2 → ↥(crossoverCapBand g),
        generalPlanarStarWindowSum T g n 2 (fun i => (j i).val + 2)
          (pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g))) X) +
      2 * ((originalCrossoverNestedPairs (H := H) X).card : ℝ≥0∞) := by
  intro Z
  rw [original_crossover_pair_card_partition T C hg X hL,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    original_crossover_disjoint_pairs_card_eq_star_sum T C hg X hL]

end WP.V5.DenseCapCount
