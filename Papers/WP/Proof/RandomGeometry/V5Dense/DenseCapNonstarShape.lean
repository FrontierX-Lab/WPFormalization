import Papers.WP.Proof.RandomGeometry.V5Dense.ActualRootedCodeImage
import Papers.WP.Proof.Local.FullTwoCarrierMatching.Histograms

/-! Shape and cusp-histogram data for the original nonstar configurations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.DenseAllrCutCode

open WP.Critical WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut Finset
open scoped BigOperators

variable {n r : ℕ}

/-- The number of physical boundary slots at one vertex of the rooted code. -/
def shapeDegree (q : RootedCutShape r) (v : Fin (r + 1)) : ℕ :=
  Fintype.card {p : Fin r × Fin 2 // q p = v}

theorem codedCut_boundaryCount_eq_histogram (g : ℕ) (q : RootedCutCode n r) (v : Fin (r + 1)) :
    (codedCut g n r q).boundaryCount v = cutCuspHistogram q.2 v + shapeDegree q.1 v := by
  rw [cutCuspHistogram_eq_card]
  exact Fintype.card_sum

theorem sum_shapeDegree (q : RootedCutShape r) : (∑ v, shapeDegree q v) = 2 * r := by
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv q)
  simpa only [shapeDegree, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm r 2] using he

theorem cutDegree_eq_rootDegree (D : MulticurveCutData n r)
    (hcuts : ∀ e, ∃ U, D.IsSide e U) (v : Fin D.components) :
    Fintype.card {p : Fin r × Fin 2 // D.edgeVertex p = v} = rootDegree D v := by
  classical
  rw [Fintype.card_subtype]
  let A := (univ : Finset (Fin r × Fin 2)).filter (fun p => D.edgeVertex p = v)
  have he : A.image Prod.fst = rootEdges D v := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨f, i⟩, hf, rfl⟩ := mem_image.mp he
      have h := (mem_filter.mp hf).2
      fin_cases i
      · exact mem_filter.mpr ⟨mem_univ _, Or.inl h⟩
      · exact mem_filter.mpr ⟨mem_univ _, Or.inr h⟩
    · intro he
      rcases (mem_filter.mp he).2 with h | h
      · exact mem_image.mpr ⟨(e, 0), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
      · exact mem_image.mpr ⟨(e, 1), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have hi : Set.InjOn Prod.fst (A : Set (Fin r × Fin 2)) := by
    rintro ⟨e, i⟩ he ⟨f, j⟩ hf h
    change e = f at h
    subst f
    have hi := (mem_filter.mp (show (e, i) ∈ A from he)).2
    have hj := (mem_filter.mp (show (e, j) ∈ A from hf)).2
    fin_cases i <;> fin_cases j
    · rfl
    · exact (endpoints_ne D hcuts e (hi.trans hj.symm)).elim
    · exact (endpoints_ne D hcuts e (hj.trans hi.symm)).elim
    · rfl
  rw [rootDegree, ← he, card_image_of_injOn hi]

theorem coded_rootDegree_eq_shapeDegree (g : ℕ) (q : RootedCutCode n r)
    (hcuts : ∀ e, ∃ U, (codedCut g n r q).IsSide e U) (v : Fin (r + 1)) :
    rootDegree (codedCut g n r q) v = shapeDegree q.1 v :=
  (cutDegree_eq_rootDegree (codedCut g n r q) hcuts v).symm

/-- Removing an edge of the actual cut determines one unique component
opposite the root. This also determines the ordered enclosed cusp count. -/
theorem cut_side_eq_of_away_from (D : MulticurveCutData n r) (e : Fin r)
    (U V : Finset (Fin D.components)) (hU : D.IsSide e U) (hV : D.IsSide e V)
    (root : Fin D.components) (hrU : root ∉ U) (hrV : root ∉ V) : U = V := by
  classical
  have sub (A B : Finset (Fin D.components)) (hA : D.IsSide e A) (hB : D.IsSide e B)
      (hra : root ∉ A) (hrb : root ∉ B) : B ⊆ A := by
    intro c hc
    by_contra hn
    have path := hA.2.2.2.2.2 root (by simp [hra]) c (by simp [hn])
    have inv (z : Fin D.components) (p : Relation.ReflTransGen (D.AdjacentWithin (univ \ A)) root z) :
        root ∈ B ↔ z ∈ B := by
      induction p with
      | refl => rfl
      | @tail p q _ hadj ih =>
        obtain ⟨hp, hq, f, hends⟩ := hadj
        have hf : f ≠ e := by
          intro h
          subst f
          have hs := side_crossing D e A hA
          have hp' : p ∉ A := (mem_sdiff.mp hp).2
          have hq' : q ∉ A := (mem_sdiff.mp hq).2
          rcases hends with ⟨h0,h1⟩ | ⟨h1,h0⟩ <;>
            rw [h0, h1] at hs <;> unfold Xor at hs <;> tauto
        have hs := side_mem_iff_of_ne D e f B hB hf
        rcases hends with ⟨h0,h1⟩ | ⟨h1,h0⟩ <;> rw [h0, h1] at hs
        · exact ih.trans hs
        · exact ih.trans hs.symm
    exact hrb ((inv c path).mpr hc)
  exact le_antisymm (sub V U hV hU hrV hrU) (sub U V hU hV hrU hrV)

private theorem singleton_side_of_degree_one (D : MulticurveCutData n r)
    (v : Fin D.components) (e : Fin r) (U : Finset (Fin D.components))
    (hU : D.IsSide e U) (hv : v ∈ U) (hslot : ∀ f : Fin r × Fin 2, D.edgeVertex f = v → f.1 = e) :
    U = {v} := by
  classical
  have hstay {p q : Fin D.components} (h : D.AdjacentWithin U p q) (hp : p = v) : q = v := by
    subst p
    obtain ⟨_, hq, f, hends⟩ := h
    have hf : f = e := by
      rcases hends with h | h
      · exact hslot (f, 0) h.1
      · exact hslot (f, 1) h.1
    subst f
    have hc := side_crossing D e U hU
    rcases hends with ⟨h0,h1⟩ | ⟨h1,h0⟩ <;>
      rw [h0, h1] at hc <;> unfold Xor at hc <;> tauto
  ext q
  constructor
  · intro hq
    have hp := hU.2.2.2.1.2 v hv q hq
    have inv (z : Fin D.components) (path : Relation.ReflTransGen (D.AdjacentWithin U) v z) :
        z = v := by
      induction path with
      | refl => rfl
      | tail _ hadj ih => exact hstay hadj ih
    exact mem_singleton.mpr (inv q hp)
  · intro hq
    exact (mem_singleton.mp hq).symm ▸ hv

/-- A nonroot leaf carries the full planar-side cusp count of its sole edge.
This supplies the compact positive mark cutoff in the leaf series. -/
theorem coded_leaf_has_planar_cusp_count (g : ℕ) (hg : 0 < g) (q : RootedCutCode n r)
    (hc : (codedCut g n r q).ConnectedWithin univ)
    (hplanar : ∀ e : Fin r, ∃ S, (codedCut g n r q).PlanarSide e S)
    (v : Fin (r + 1)) (hv : v ≠ 0) (hd : shapeDegree q.1 v = 1) :
    ∃ e : Fin r, ∃ S, (codedCut g n r q).PlanarSide e S ∧ cutCuspHistogram q.2 v = S.card := by
  classical
  let D := codedCut g n r q
  have hcuts : ∀ e, ∃ U, D.IsSide e U := by
    intro e
    obtain ⟨_, U, hU, _, _⟩ := hplanar e
    exact ⟨U, hU⟩
  let A := (univ : Finset (Fin r × Fin 2)).filter (fun p => q.1 p = v)
  have hA : A.card = 1 := (Fintype.card_subtype (fun p : Fin r × Fin 2 => q.1 p = v)).symm.trans hd
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hA
  have hslot (f : Fin r × Fin 2) (hf : D.edgeVertex f = v) : f = p := by
    have hm : f ∈ A := mem_filter.mpr ⟨mem_univ _, hf⟩
    rwa [hp, mem_singleton] at hm
  obtain ⟨S, U, hU, hUg, hS⟩ := hplanar p.1
  have hr : (0 : Fin (r + 1)) ∉ U :=
    root_not_mem_planar_side D hc hcuts (0 : Fin (r + 1)) (by simpa [D, codedCut] using hg) p.1 U hU hUg
  have hvU : v ∈ U := by
    by_contra hvU
    have path := hU.2.2.2.2.2 (0 : Fin (r + 1)) (by simp [hr]) v (by simp [hvU])
    have hstay : ∀ {a b : Fin (r + 1)}, D.AdjacentWithin (univ \ U) a b →
        a ≠ v → b ≠ v := by
      intro a b hab ha hb
      subst b
      obtain ⟨haU, _, f, hends⟩ := hab
      have hf : f = p.1 := by
        rcases hends with h | h
        · exact congrArg Prod.fst (hslot (f, 1) h.2)
        · exact congrArg Prod.fst (hslot (f, 0) h.2)
      subst f
      have hx := side_crossing D p.1 U hU
      have haU' := (mem_sdiff.mp haU).2
      rcases hends with ⟨h0,h1⟩ | ⟨h1,h0⟩ <;>
        rw [h0,h1] at hx <;> unfold Xor at hx <;> tauto
    have inv (z : Fin (r + 1))
        (p : Relation.ReflTransGen (D.AdjacentWithin (univ \ U)) (0 : Fin (r + 1)) z) :
        z ≠ v := by
      induction p with
      | refl => exact hv.symm
      | tail _ hadj ih => exact hstay hadj ih
    exact (inv v path) rfl
  have he := singleton_side_of_degree_one D v p.1 U hU hvU (fun f hf => congrArg Prod.fst (hslot f hf))
  refine ⟨p.1, S, ⟨U, hU, hUg, hS⟩, ?_⟩
  rw [← hS, he, cutCuspHistogram_eq_card, Fintype.card_subtype]
  simp [D, codedCut, MulticurveCutData.cuspSet]

end WP.V5.DenseAllrCutCode
