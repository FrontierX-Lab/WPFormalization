import Papers.WP.Proof.AlgebraicGeometry.ActualReciprocalPoleRegularSum

/-! Reciprocal pole coordinates at finitely many disjoint actual points
glue to one original pair of reciprocal sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type}

private abbrev allExcept (V : ι → X.Opens) (i : ι) := ⨅ j : {j // j ≠ i}, V j.val

private theorem all_eq_inf (V : ι → X.Opens) (i : ι) :
    iInf V = V i ⊓ allExcept V i := by
  apply le_antisymm
  · exact le_inf (iInf_le V i) (le_iInf fun j => iInf_le V j.val)
  · apply le_iInf
    intro j
    by_cases hj : j = i
    · exact hj ▸ inf_le_left
    · exact inf_le_right.trans (iInf_le (fun k : {k : ι // k ≠ i} => V k.val) ⟨j,hj⟩)

private theorem summands_except [Fintype ι] [DecidableEq ι] {M : Type} [AddCommMonoid M]
    (u : ι → M) (i : ι) :
    (∑ j, u j) = u i + ∑ j : {j // j ≠ i}, u j.val := by
  have h : (∑ j ∈ Finset.univ.erase i, u j) = ∑ j : {j : ι // j ≠ i}, u j.val :=
    Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp) u
  rw [← h, add_comm]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

private theorem reciprocal_restriction {A V W : X.Opens} (hA : W ≤ A) (hV : W ≤ V)
    (g : Γ(X, A)) (f : Γ(X, V))
    (h : actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
      actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1) :
    actualPoleRestrict hA g * actualPoleRestrict hV f = 1 := by
  have hh := congrArg (actualPoleRestrict (le_inf hA hV)) h
  rwa [map_mul, actualPoleRestrict_comp, actualPoleRestrict_comp, map_one] at hh

set_option maxHeartbeats 2400000 in
-- The common finite section and the inverse sections are glued on their literal original opens.
/-- If each pole separately has a reciprocal chart on the original scheme,
the sum of their finite sections has one reciprocal chart around all the
poles, with the same union of pole loci. -/
theorem exists_actualCombinedReciprocalPoles [Finite ι]
    (A V : ι → X.Opens) (g : ∀ i, Γ(X, A i)) (f : ∀ i, Γ(X, V i))
    (hCover : ∀ i, A i ⊔ V i = ⊤)
    (hBasic : ∀ i, X.basicOpen (g i) = A i ⊓ V i)
    (hDisj : ∀ i j : ι, i ≠ j → ∀ x : X, x ∉ V i → x ∈ V j)
    (hRec : ∀ i, actualPoleRestrict (show A i ⊓ V i ≤ A i from inf_le_left) (g i) *
      actualPoleRestrict (show A i ⊓ V i ≤ V i from inf_le_right) (f i) = 1) :
    ∃ (B : X.Opens) (g' : Γ(X, B)) (f' : Γ(X, iInf V)),
      B ⊔ iInf V = ⊤ ∧ X.basicOpen g' = B ⊓ iInf V ∧
        actualPoleRestrict (show B ⊓ iInf V ≤ B from inf_le_left) g' *
          actualPoleRestrict (show B ⊓ iInf V ≤ iInf V from inf_le_right) f' = 1 := by
  classical
  let := Fintype.ofFinite ι
  let W := iInf V
  let J (i : ι) := A i ⊓ allExcept V i
  let a (i : ι) : Γ(X, J i) := actualPoleRestrict inf_le_left (g i)
  let z : Γ(X, W) := ∑ i, actualPoleRestrict (iInf_le V i) (f i)
  let b (i : ι) : Γ(X, J i) :=
    ∑ j : {j // j ≠ i}, actualPoleRestrict (inf_le_right.trans (iInf_le _ j)) (f j.val)
  have hJ (i : ι) (j : ι) (hji : j ≠ i) : J i ≤ V j :=
    inf_le_right.trans (iInf_le (fun k : {k : ι // k ≠ i} => V k.val) ⟨j,hji⟩)
  have hA (i : ι) : J i ≤ A i := inf_le_left
  have hBasicA (i : ι) : X.basicOpen (a i) = J i ⊓ V i := by
    change X.basicOpen (X.presheaf.map (homOfLE (hA i)).op (g i)) = _
    rw [Scheme.basicOpen_res, hBasic, ← inf_assoc, inf_eq_left.mpr (hA i)]
  have hSum (i : ι) :
      actualPoleRestrict (show J i ⊓ W ≤ W from inf_le_right) z =
        actualPoleRestrict (show J i ⊓ W ≤ V i from inf_le_right.trans (iInf_le V i)) (f i) +
          actualPoleRestrict (show J i ⊓ W ≤ J i from inf_le_left) (b i) := by
    unfold z b
    rw [map_sum, map_sum]
    let hW : J i ⊓ W ≤ W := inf_le_right
    let hR : J i ⊓ W ≤ J i := inf_le_left
    let k (j : ι) : Γ(X, J i ⊓ W) :=
      actualPoleRestrict (hW.trans (iInf_le V j)) (f j)
    calc
      _ = ∑ j, k j := Finset.sum_congr rfl (fun j _ =>
        actualPoleRestrict_comp hW (iInf_le V j) (f j))
      _ = k i + ∑ j : {j // j ≠ i}, k j.val := summands_except k i
      _ = _ := congrArg (k i + ·) (Finset.sum_congr rfl (fun j _ =>
        (actualPoleRestrict_comp hR (hJ i j.val j.property) (f j.val)).symm))
  have hRelation (i : ι) :
      actualPoleRestrict (show J i ⊓ W ≤ J i from inf_le_left) (a i) *
        actualPoleRestrict (show J i ⊓ W ≤ W from inf_le_right) z =
          1 + actualPoleRestrict (show J i ⊓ W ≤ J i from inf_le_left) (a i * b i) := by
    rw [hSum, mul_add, map_mul]
    change actualPoleRestrict (show J i ⊓ W ≤ J i from inf_le_left)
      (actualPoleRestrict (hA i) (g i)) * _ + _ = _
    rw [actualPoleRestrict_comp]
    rw [reciprocal_restriction (inf_le_left.trans (hA i))
      (inf_le_right.trans (iInf_le V i)) (g i) (f i) (hRec i)]
  let B (i : ι) := X.basicOpen (1 + a i * b i)
  have hB (i : ι) : B i ≤ J i := X.basicOpen_le _
  choose e hCov hBasicB hc using fun i =>
    exists_actualReciprocalRegularSumChart (J i) W (a i) (b i) z (hRelation i)
  have hBcov (i : ι) : B i ⊔ (J i ⊓ V i) = J i := by rw [← hBasicA]; exact hCov i
  have hOpen (i : ι) : X.basicOpen (e i) = B i ⊓ W := by
    have hE : B i ≤ allExcept V i := (hB i).trans inf_le_right
    rw [hBasicB i, hBasicA, ← inf_assoc, inf_eq_left.mpr (hB i)]
    change B i ⊓ V i = B i ⊓ iInf V
    rw [all_eq_inf V i]
    exact le_antisymm
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hE)))
      (le_inf inf_le_left (inf_le_right.trans inf_le_left))
  have hPairs (i j : ι) (hij : i ≠ j) : B i ⊓ B j ≤ W := by
    apply le_iInf
    intro k
    by_cases h : k = i
    · subst k
      exact inf_le_right.trans ((hB j).trans (hJ j i hij))
    · exact inf_le_left.trans ((hB i).trans (hJ i k h))
  have hCompatibility : TopCat.Presheaf.IsCompatible (structureAb X).obj B e := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · let T := B i ⊓ B j
      let hT : T ≤ W := hPairs i j hij
      let x : Γ(X, T) := actualPoleRestrict inf_le_left (e i)
      let y : Γ(X, T) := actualPoleRestrict inf_le_right (e j)
      let w : Γ(X, T) := actualPoleRestrict hT z
      have hx : x * w = 1 := reciprocal_restriction inf_le_left hT _ _ (hc i)
      have hy : y * w = 1 := reciprocal_restriction inf_le_right hT _ _ (hc j)
      change x = y
      calc
        x = x * (y * w) := by rw [hy, mul_one]
        _ = y * (x * w) := by ac_rfl
        _ = y := by rw [hx, mul_one]
  let B₀ := iSup B
  obtain ⟨u,hu,_⟩ := TopCat.Sheaf.existsUnique_gluing' (structureAb X) B B₀
    (fun i => homOfLE (le_iSup B i)) le_rfl e hCompatibility
  change Γ(X, B₀) at u
  have hu' (i : ι) : actualPoleRestrict (le_iSup B i) u = e i := hu i
  have hc₀ : B₀ ⊔ W = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ W
    · exact Or.inr hx
    · have ht : ¬∀ i, x ∈ V i := by
        intro hall
        apply hx
        change x ∈ (↑(iInf V) : Set X)
        rw [Opens.coe_iInf, Set.mem_iInter]
        exact fun i => hall i
      obtain ⟨i,hi⟩ := not_forall.mp ht
      have hA' : x ∈ A i := by
        have h : x ∈ A i ⊔ V i := (hCover i).symm ▸ Set.mem_univ x
        exact h.resolve_right hi
      have hJ' : x ∈ J i := by
        refine ⟨hA',?_⟩
        change x ∈ (↑(iInf (fun j : {j : ι // j ≠ i} => V j.val)) : Set X)
        rw [Opens.coe_iInf, Set.mem_iInter]
        exact fun j => hDisj i j.val j.property.symm x hi
      have hB' : x ∈ B i := by
        have h : x ∈ B i ⊔ (J i ⊓ V i) := (hBcov i).symm ▸ hJ'
        exact h.resolve_right (fun hu => hi hu.2)
      exact Or.inl (Opens.mem_iSup.mpr ⟨i,hB'⟩)
  refine ⟨B₀,u,z,hc₀,?_,?_⟩
  · ext x
    constructor
    · intro hx
      have hxB : x ∈ B₀ := X.basicOpen_le u hx
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hxB
      have hi' : x ∈ X.basicOpen (e i) := by
        rw [← hu' i, Scheme.basicOpen_res]
        exact ⟨hi,hx⟩
      rw [hOpen i] at hi'
      exact ⟨hxB,hi'.2⟩
    · rintro ⟨hx,hw⟩
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
      have h : x ∈ X.basicOpen (e i) := (hOpen i).symm ▸ ⟨hi,hw⟩
      rw [← hu' i, Scheme.basicOpen_res] at h
      exact h.2
  · apply TopCat.Presheaf.IsSheaf.section_ext (structureAb X).property
    intro x hx
    have hB₀ : x ∈ B₀ := hx.1
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hB₀
    let Q := B i ⊓ W
    let hQ : Q ≤ B₀ ⊓ W := inf_le_inf_right W (le_iSup B i)
    refine ⟨Q,hQ,⟨hi,hx.2⟩,?_⟩
    change actualPoleRestrict hQ (actualPoleRestrict inf_le_left u *
      actualPoleRestrict inf_le_right z) = actualPoleRestrict hQ 1
    rw [map_mul, map_one, actualPoleRestrict_comp, actualPoleRestrict_comp,
      ← actualPoleRestrict_comp inf_le_left (le_iSup B i), hu']
    exact hc i

end WP.AlgebraicGeometry.MarkedCurves
