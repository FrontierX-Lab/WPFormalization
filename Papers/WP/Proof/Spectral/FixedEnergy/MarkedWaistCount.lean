import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistRecording
import Papers.WP.Proof.Spectral.FixedEnergy.DisjointWaistMoments

/-! The finite square decomposition on a selected set of physical waists. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Critical.DisjointPants
open scoped Classical

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (I : Set ℝ)

private abbrev MarkedWaist := {γ : ↥(H.shortPlanar X 2 L) // H.length γ.val ∈ I}

private abbrev MarkedWaistTuple (r : ℕ) :=
  {γ : H.OrderedPlanarTuple X 2 L r // ∀ i, H.length (γ.val i) ∈ I}

private def markedWaistTupleEquiv (r : ℕ) :
    MarkedWaistTuple (H := H) X L I r ≃ (Fin r ↪ MarkedWaist (H := H) X L I) where
  toFun γ :=
    { toFun i := ⟨⟨γ.val.val i, γ.val.property.2 i⟩, γ.property i⟩
      inj' := fun _ _ he => γ.val.property.1 (congrArg (fun q : MarkedWaist (H := H) X L I => q.val.val) he) }
  invFun γ := ⟨⟨fun i => (γ i).val.val,
    (fun _ _ he => γ.injective (Subtype.ext (Subtype.ext he))),
    fun i => (γ i).val.property⟩, fun i => (γ i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem markedWaistTuple_card (r : ℕ) :
    Nat.card (MarkedWaistTuple (H := H) X L I r) = (Nat.card (MarkedWaist (H := H) X L I)).descFactorial r := by
  rw [Nat.card_congr (markedWaistTupleEquiv (H := H) X L I r), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin, Nat.card_eq_fintype_card]

private theorem windowCount_one_eq_markedWaist_card :
    windowCount T X L (fun _ : Fin 1 => I) = Nat.card (MarkedWaist (H := H) X L I) := by
  let e : {γ : OrderedTuple T (r := 1) X L // ∀ i, H.length (γ.val.val i) ∈ I} ≃
      MarkedWaistTuple (H := H) X L I 1 :=
    { toFun := fun γ => ⟨γ.val.val, γ.property⟩
      invFun := fun γ => ⟨⟨γ.val, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩,
        γ.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [windowCount, Nat.card_congr e, markedWaistTuple_card, Nat.descFactorial_one]

/-- Counting singleton slots over a selected set records exactly the
filtered catalogue of the original unoriented geodesics. -/
theorem windowCount_one_eq_filter_shortPlanar :
    windowCount T X L (fun _ : Fin 1 => I) =
      ((H.shortPlanar X 2 L).filter fun γ => H.length γ ∈ I).card := by
  let e : MarkedWaist (H := H) X L I ≃
      {γ // γ ∈ (H.shortPlanar X 2 L).filter fun γ => H.length γ ∈ I} :=
    { toFun := fun γ => ⟨γ.val.val, Finset.mem_filter.mpr ⟨γ.val.property, γ.property⟩⟩
      invFun := fun γ => ⟨⟨γ.val, (Finset.mem_filter.mp γ.property).1⟩,
        (Finset.mem_filter.mp γ.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [windowCount_one_eq_markedWaist_card, Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The marked diagonal is no larger than the full diagonal. -/
theorem windowCount_one_le_pantsCount :
    windowCount T X L (fun _ : Fin 1 => I) ≤ H.pantsCount X L := by
  rw [windowCount_one_eq_filter_shortPlanar]
  change _ ≤ H.planarCount X 2 L
  rw [H.planarCount_eq_card]
  exact Finset.card_filter_le _ _

/-- Selecting both marked waists only removes pairs from the full
physical intersecting catalogue. -/
theorem marked_intersectingWaistPair_count_le :
    Nat.card {γ : IntersectingPantsPair T X L // ∀ i, H.length (γ.val i) ∈ I} ≤
      Nat.card (IntersectingPantsPair T X L) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- A finite ordered square splits into singletons, disjoint pairs and
intersecting pairs with both waists in the selected set. -/
theorem marked_waist_count_sq_decomposition {A : AmbientRealization H}
    (AC : AmbientCurveCompatibility A T) :
    windowCount T X L (fun _ : Fin 1 => I) ^ 2 =
      windowCount T X L (fun _ : Fin 1 => I) + windowCount T X L (fun _ : Fin 2 => I) +
        Nat.card {γ : IntersectingPantsPair T X L // ∀ i, H.length (γ.val i) ∈ I} := by
  let U := MarkedWaistTuple (H := H) X L I 2
  let p (γ : U) := T.disjoint (γ.val.val 0) (γ.val.val 1)
  have hp (γ : U) : p γ ↔ ∀ i j : Fin 2, i ≠ j → T.disjoint (γ.val.val i) (γ.val.val j) := by
    constructor
    · intro hd i j hij
      have hneq : γ.val.val 0 ≠ γ.val.val 1 := γ.val.property.1.ne (by decide)
      have hsym := (AC.disjoint_iff g n X (γ.val.val 1) (γ.val.val 0) hneq.symm).mpr
        ((AC.disjoint_iff g n X (γ.val.val 0) (γ.val.val 1) hneq).mp hd).symm
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hd
      · exact hsym
      · exact (hij rfl).elim
    · intro h
      exact h 0 1 (by decide)
  let eD : {γ : U // p γ} ≃
      {γ : OrderedTuple T (r := 2) X L // ∀ i, H.length (γ.val.val i) ∈ I} :=
    { toFun := fun γ => ⟨⟨γ.val.val, (hp γ.val).mp γ.property⟩, γ.val.property⟩
      invFun := fun γ => ⟨⟨γ.val.val, γ.property⟩, (hp ⟨γ.val.val, γ.property⟩).mpr γ.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eI : {γ : U // ¬p γ} ≃
      {γ : IntersectingPantsPair T X L // ∀ i, H.length (γ.val i) ∈ I} :=
    { toFun := fun γ => ⟨⟨γ.val.val.val, γ.val.val.property.2, γ.val.val.property.1,
        γ.property⟩, γ.val.property⟩
      invFun := fun γ => ⟨⟨⟨γ.val.val, γ.val.property.2.1, γ.val.property.1⟩, γ.property⟩,
        γ.val.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hParts := Nat.card_congr (Equiv.sumCompl p).symm
  rw [Nat.card_sum, Nat.card_congr eD, Nat.card_congr eI] at hParts
  change Nat.card U = windowCount T X L (fun _ : Fin 2 => I) + _ at hParts
  let N := windowCount T X L (fun _ : Fin 1 => I)
  have hCard : Nat.card U = N.descFactorial 2 := by
    change Nat.card (MarkedWaistTuple (H := H) X L I 2) =
      (windowCount T X L (fun _ : Fin 1 => I)).descFactorial 2
    rw [windowCount_one_eq_markedWaist_card, markedWaistTuple_card]
  have hSquare : N ^ 2 = N + N.descFactorial 2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, Nat.descFactorial_succ, Nat.descFactorial_one]
    cases N with
    | zero => decide
    | succ n => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; ring
  change N ^ 2 = N + _ + _
  omega

end WP.V5.Stage1.FixedEnergy
