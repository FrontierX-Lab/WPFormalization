import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarShape
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMixedFactorialCount
import Papers.WP.Proof.RandomGeometry.GeneralPlanarRemainderRealIntegration

/-! The actual ordered nonstar orbit sum grouped by literal cut codes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.DenseAllrCutCode
open WP WP.Critical WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.EndpointWaists
open Finset Set MeasureTheory
open scoped BigOperators ENNReal
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} {a b : Fin r → ℝ}

/-- The original nonstar orbit registered once for each original ordered
cusp-type allocation whose marks lie in the requested rectangles. -/
abbrev CapRemainderCatalog (g n r : ℕ) (a b : Fin r → ℝ) :=
  Σ j : CapStarAllocation g n r a b,
    GeneralPlanarRemainderOrbit T g n r (fun i => (j i).val + 2)

private theorem cap_mark_of_index {g n j : ℕ} (marks : Set ℝ)
    (hj : j ∈ capScoreMarkIndices g n marks) : capMark g n (j+2) ∈ marks := by
  classical
  exact (Finset.mem_filter.mp hj).2

theorem valid_cap_mark (j : CapStarAllocation g n r a b) (i : Fin r) :
    capMark g n ((j i).val + 2) ∈ Ioc (a i) (b i) := by
  exact cap_mark_of_index (Ioc (a i) (b i)) (j i).property

private theorem planarSide_cuspSet_unique (D : MulticurveCutData n r)
    (hc : D.ConnectedWithin Finset.univ) (hcuts : ∀ e, ∃ U, D.IsSide e U)
    (root : Fin D.components) (hr : 0 < D.genus root)
    (e : Fin r) (A B : Finset (Fin n)) (hA : D.PlanarSide e A) (hB : D.PlanarSide e B) :
    A = B := by
  obtain ⟨U, hu, hUg, rfl⟩ := hA
  obtain ⟨V, hv, hVg, rfl⟩ := hB
  have he := cut_side_eq_of_away_from D e U V hu hv root
    (root_not_mem_planar_side D hc hcuts root hr e U hu hUg)
    (root_not_mem_planar_side D hc hcuts root hr e V hv hVg)
  rw [he]

def capRemainderCode (hg : 1 ≤ g) (p : CapRemainderCatalog T g n r a b) : RootedCutCode n r :=
  actualRootedCode T hg p.2.val

/-- Orbit uniqueness after summing over moving cusp types. The SAME labelled
cut determines each ordered enclosed cusp count, so summing all types
does not produce any additional multiplicity. -/
theorem capRemainderCode_injective (hg : 1 ≤ g) :
    Function.Injective (capRemainderCode T (n := n) (r := r) (a := a) (b := b) hg) := by
  rintro ⟨j, o⟩ ⟨k, p⟩ he
  have io := actualRootedCodeIso T hg o.val
  have ip := actualRootedCodeIso T hg p.val
  change actualRootedCode T hg o.val = actualRootedCode T hg p.val at he
  rw [he] at io
  have hp : o.val.val = p.val.val := T.cut_classifies _ _ ⟨io.symm.trans ip⟩
  have hcuts := generalPlanarOrbit_sides T o.val
  have hr := (generalPlanarOrbitRoot_spec T hg o.val).1
  have hk : j = k := by
    funext i
    apply Subtype.ext
    obtain ⟨S, hS, hSc⟩ := o.val.property i
    obtain ⟨U, hU, hUc⟩ := p.val.property i
    rw [← hp] at hU
    have hSU := planarSide_cuspSet_unique _ (T.cut_connected o.val.val) hcuts
      (generalPlanarOrbitRoot T hg o.val) (by omega) i S U hS hU
    exact Nat.add_right_cancel (hSc.symm.trans ((congrArg Finset.card hSU).trans hUc))
  subst k
  congr
  exact Subtype.ext (Subtype.ext hp)

private theorem coded_rdegree_eq_actual (hg : 1 ≤ g) (p : CapRemainderCatalog T g n r a b) :
    shapeDegree (capRemainderCode T hg p).1 0 = generalPlanarOrbitDegree T hg p.2.val := by
  let o := p.2.val
  let v := actualRootEquiv T hg o
  have hv := actualRootEquiv_zero T hg o
  have hr := (actualGenusRoot_spec T hg o).1
  have hr' : actualGenusRoot T hg o = generalPlanarOrbitRoot T hg o := by
    by_contra hn
    have he := (generalPlanarOrbitRoot_spec T hg o).2 _ hn
    omega
  have ei : {q : Fin r × Fin 2 // (capRemainderCode T hg p).1 q = 0} ≃
      {q : Fin r × Fin 2 // (T.cut o.val).edgeVertex q = generalPlanarOrbitRoot T hg o} := by
    refine Equiv.subtypeEquiv (Equiv.refl _) (fun q => ?_)
    change v.symm ((T.cut o.val).edgeVertex q) = (0 : Fin (r+1)) ↔ _
    rw [← hr', v.symm_apply_eq, hv]
    rfl
  have hcard := Fintype.card_congr ei
  rw [cutDegree_eq_rootDegree _ (generalPlanarOrbit_sides T o)] at hcard
  exact hcard

/-- The exact order and root degree, with the child total over nonroot
vertices, follow from actual cut topology. -/
theorem cap_remainder_degree_data (hg : 1 ≤ g) (p : CapRemainderCatalog T g n r a b) :
    let q := capRemainderCode T hg p
    let d := shapeDegree q.1 0
    1 ≤ d ∧ d < r ∧
      (∀ i : Fin r, 1 ≤ shapeDegree q.1 i.succ) ∧
      (∑ i : Fin r, (shapeDegree q.1 i.succ - 1)) = r-d := by
  intro q d
  have hmem : q ∈ actualCodeImage T hg := (mem_actualCodeImage T hg q).2 ⟨p.2.val, rfl⟩
  have hc := actualCodeImage_connected T hg q hmem
  have hcuts : ∀ e, ∃ U, (codedCut g n r q).IsSide e U := by
    intro e
    obtain ⟨_, ⟨U, hU, _, _⟩, _⟩ := actualCodeImage_planar_sides T hg q hmem e
    exact ⟨U, hU⟩
  have hlt : d < r := (coded_rdegree_eq_actual T hg p).trans_lt
    (generalPlanarRemainder_degree_lt T hg p.2)
  have C (v : Fin (r+1)) : 1 ≤ shapeDegree q.1 v := by
    rw [← coded_rootDegree_eq_shapeDegree g q hcuts v]
    exact rootDegree_pos _ hc hcuts (by omega) v
  refine ⟨C 0, hlt, fun i => C i.succ, ?_⟩
  have hsum := sum_shapeDegree q.1
  rw [Fin.sum_univ_succ] at hsum
  have he : (∑ i : Fin r, (shapeDegree q.1 i.succ - 1)) + r =
      ∑ i : Fin r, shapeDegree q.1 i.succ := by
    calc
      _ = ∑ i : Fin r, ((shapeDegree q.1 i.succ - 1) + 1) := by
        rw [Finset.sum_add_distrib]; simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (C i.succ)
  change d + (∑ i : Fin r, shapeDegree q.1 i.succ) = _ at hsum
  omega

/-- The sum of the nonroot histogram cells equals the occupied actual
planar cusp count. -/
theorem codedCut_planarCuspCount_eq_histogram (g : ℕ) (q : RootedCutCode n r) :
    planarCuspCount (codedCut g n r q) (0 : Fin (r+1)) =
      ∑ i : Fin r, cutCuspHistogram q.2 i.succ := by
  classical
  let z : Fin (r+1) := 0
  have hsum := cutCuspHistogram_sum q.2
  rw [Fin.sum_univ_succ] at hsum
  have hpart := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => q.2 i = z)
  have hroot : ((Finset.univ : Finset (Fin n)).filter fun i => q.2 i = z).card =
      cutCuspHistogram q.2 z := by rw [cutCuspHistogram_eq_card, Fintype.card_subtype]
  have hplan :
      ((Finset.univ : Finset (Fin n)).filter fun i => q.2 i ≠ z).card =
        planarCuspCount (codedCut g n r q) z := by
    simp [planarCuspCount, nonrootVertices, MulticurveCutData.cuspSet, codedCut]
  have hp : cutCuspHistogram q.2 z + planarCuspCount (codedCut g n r q) z = n := by
    rw [← hroot, ← hplan]
    simpa only [Finset.card_univ, Fintype.card_fin] using hpart
  change cutCuspHistogram q.2 z + _ = _ at hsum
  exact Nat.add_left_cancel (hp.trans hsum.symm)

theorem cap_remainder_cusp_data (hg : 1 ≤ g) (p : CapRemainderCatalog T g n r a b)
    (A : ℝ) (hA : ∀ i, A ≤ a i) :
    let q := capRemainderCode T hg p
    let h := cutCuspHistogram q.2
    let d := shapeDegree q.1 0
    let K := ∑ i : Fin r, h i.succ
    r+d ≤ K ∧ K ≤ ∑ i, ((p.1 i).val+2) ∧
      (∀ i : Fin r, 3 ≤ h i.succ + shapeDegree q.1 i.succ) ∧
      (∀ i : Fin r, shapeDegree q.1 i.succ = 1 →
        A ≤ denseEpsilon g n * ((h i.succ : ℝ)-1)) := by
  intro q h d K
  have hmem : q ∈ actualCodeImage T hg := (mem_actualCodeImage T hg q).2 ⟨p.2.val, rfl⟩
  let D := codedCut g n r q
  let z : Fin (r+1) := 0
  have hc : D.ConnectedWithin Finset.univ := actualCodeImage_connected T hg q hmem
  have hst : ∀ c, Stable (D.genus c) (D.boundaryCount c) := actualCodeImage_stable T hg q hmem
  have hk (i : Fin r) : ∃ S, D.PlanarSide i S ∧ S.card = (p.1 i).val+2 :=
    actualCodeImage_planar_sides T hg q hmem i
  choose S hS hSc using hk
  choose U hU hUg hUS using hS
  have hcuts (e : Fin r) : ∃ V, D.IsSide e V := ⟨U e, hU e⟩
  have hz (c : Fin (r+1)) (hn : c ≠ z) : D.genus c = 0 := by
    change (if c = (0 : Fin (r+1)) then g else 0) = 0
    rw [if_neg hn]
  have hgpos : 0 < g := by omega
  have hroot : 0 < D.genus z := by simpa [D, codedCut, z] using hgpos
  have hK : planarCuspCount D z = K := codedCut_planarCuspCount_eq_histogram g q
  have hd : rootDegree D z = d := coded_rootDegree_eq_shapeDegree g q hcuts z
  have hL := planarCuspCount_lower D hc hcuts z hz hst
  have hUpp := planarCuspCount_upper D hc U hU hUg z hroot _ (fun i => (hUS i).symm ▸ hSc i)
  rw [hK, hd] at hL
  rw [hK] at hUpp
  refine ⟨hL, hUpp, ?_, ?_⟩
  · intro i
    have hi := hst i.succ
    rw [hz i.succ (Fin.succ_ne_zero _), show D.boundaryCount i.succ =
      h i.succ + shapeDegree q.1 i.succ from codedCut_boundaryCount_eq_histogram g q i.succ] at hi
    unfold Stable at hi
    omega
  · intro i hdeg
    obtain ⟨e, S', hS', he⟩ := coded_leaf_has_planar_cusp_count g hg q hc
      (fun e => ⟨S e, U e, hU e, hUg e, hUS e⟩) i.succ (Fin.succ_ne_zero _) hdeg
    have hEq := planarSide_cuspSet_unique D hc hcuts z hroot e S' (S e)
      hS' ⟨U e, hU e, hUg e, hUS e⟩
    change h i.succ = _ at he
    rw [he, hEq, hSc e]
    exact (hA e).trans (valid_cap_mark p.1 e).1.le

end WP.V5.DenseAllrCutCode
