import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ReflectedScreenedCap
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ReflectedFrickeMajorant

/-! The exact rooted count on the full isometry image of a compact
Fricke screen is controlled by the two genuine marked counts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedSource WP.V5.Stage1
open WP.External.HyperbolicPacking

private theorem reflectedWaistSideRoot_involutive : Function.Involutive reflectedWaistSideRoot := by
  intro p
  apply Subtype.ext
  rw [reflectedWaistSideRoot_val,reflectedWaistSideRoot_val]
  dsimp only
  rw [reflectingPSL_involutive,reflectedSurface_involutive]
  apply congrArg (Prod.mk p.val.1)
  change UpperHalfPlane.J • (UpperHalfPlane.J • p.val.2) = p.val.2
  rw [smul_smul,← pow_two,UpperHalfPlane.J_sq,one_smul]

private theorem reflected_deck_eq (Γ : SurfaceGroup) (a : Deck Γ) :
    (isometricDeckEquiv Γ (reflectedSurface Γ) verticalReflectIsometry
      (reflectedSurface_deck_conjugacy Γ) a : PSL2) = reflectingPSL a := by
  apply pslToIsometryHom_injective
  rw [isometricDeckEquiv_hom,reflectingPSL_toIsometry]

private theorem reflected_cuspConj_iff (Γ : SurfaceGroup) (a b : PSL2)
    (ha : a ∈ Γ.val.group) (hb : b ∈ Γ.val.group) :
    cuspConjugate (reflectedSurface Γ) (reflectingPSL a) (reflectingPSL b) ↔
      cuspConjugate Γ a b := by
  let a₀ : Deck Γ := ⟨a,ha⟩
  let b₀ : Deck Γ := ⟨b,hb⟩
  have h := cuspConjugate_isometricDeckEquiv_iff (reflectedSurface_deck_conjugacy Γ) a₀ b₀
  rwa [reflected_deck_eq,reflected_deck_eq] at h

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))
  (k : ℕ) (d L t B : ℝ)

def intrinsicRootFrickeWaist (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  displacement a ≤ B ∧ ∃ p : WaistSideRoot, p.val = ((Γ,a),UpperHalfPlane.I) ∧
    intrinsicFrickeScreenedSide S Z σ k d L t p

/-- Membership in the exact geometric screen is visible in one of its
two actual orientations. -/
theorem intrinsicRootFrickeWaist_iff_oriented (Γ : SurfaceGroup) (a : PSL2) :
    intrinsicRootFrickeWaist S Z σ k d L t B Γ a ↔
      rootFrickeScreenedWaist S Z σ k d L t B Γ a ∨
        rootFrickeScreenedWaist S Z σ k d L t B (reflectedSurface Γ) (reflectingPSL a) := by
  constructor
  · rintro ⟨hD,p,hP,hScreen⟩
    rcases (intrinsicFrickeScreenedSide_iff_reflected S Z σ k d L t p).mp hScreen with h | h
    · exact Or.inl ⟨hD,p,hP,h⟩
    · refine Or.inr ⟨by rwa [reflection_displacement],reflectedWaistSideRoot p,?_,h⟩
      rw [reflectedWaistSideRoot_val,hP,verticalReflectIsometry_fixes_root]
  · rintro (⟨hD,p,hP,h⟩ | ⟨hD,p,hP,h⟩)
    · exact ⟨hD,p,hP,(intrinsicFrickeScreenedSide_iff_reflected S Z σ k d L t p).mpr (Or.inl h)⟩
    · refine ⟨by rwa [reflection_displacement] at hD,reflectedWaistSideRoot p,?_,?_⟩
      · rw [reflectedWaistSideRoot_val,hP,reflectedSurface_involutive,reflectingPSL_involutive,
          verticalReflectIsometry_fixes_root]
      · apply (intrinsicFrickeScreenedSide_iff_reflected S Z σ k d L t _).mpr
        right
        rwa [reflectedWaistSideRoot_involutive]

def hasAtLeastIntrinsicRootFrickeWaists (Γ : SurfaceGroup) (j : ℕ) : Prop :=
  ∃ a : Fin j → PSL2, (∀ i, intrinsicRootFrickeWaist S Z σ k d L t B Γ (a i)) ∧
    Pairwise fun i l => ¬cuspConjugate Γ (a i) (a l)

/-- The actual cap classes counted once across the two orientations. -/
def intrinsicRootFrickeWaistCount (Γ : SurfaceGroup) : ℕ :=
  sSup {j | hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B Γ j}

private theorem truncate_oriented_classes (Γ : SurfaceGroup) {j : ℕ} (a : Fin j → PSL2)
    (hPair : Pairwise fun i l => ¬cuspConjugate Γ (a i) (a l)) (P : Finset (Fin j))
    (hP : ∀ i ∈ P, rootFrickeScreenedWaist S Z σ k d L t B Γ (a i)) :
    P.card ≤ rootFrickeScreenedWaistCount S Z σ k d L t B Γ := by
  classical
  let e := (Fintype.equivFin ↥P).symm
  rw [←Fintype.card_coe]
  apply (le_rootFrickeScreenedWaistCount_iff S Z σ k d L t B Γ _).mpr
  refine ⟨fun i => a (e i).val,fun i => hP _ (e i).property,?_⟩
  intro i l hne h
  exact hPair (fun he => hne (e.injective (Subtype.ext he))) h

private theorem intrinsicWitness_count_bound (Γ : SurfaceGroup) {j : ℕ}
    (h : hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B Γ j) :
    j ≤ reflectedFrickeRootMajorant S Z σ k d L t B Γ := by
  classical
  obtain ⟨a,hA,hPair⟩ := h
  let T (i : Fin j) := rootFrickeScreenedWaist S Z σ k d L t B Γ (a i)
  let P := Finset.univ.filter T
  let Q := Finset.univ.filter (fun i => ¬T i)
  have hP := truncate_oriented_classes S Z σ k d L t B Γ a hPair P
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hMem (i : Fin j) : a i ∈ Γ.val.group := by
    obtain ⟨_,p,hP,_⟩ := hA i
    have h := p.property.1
    rwa [hP] at h
  have hDis : Pairwise (fun i l => ¬cuspConjugate (reflectedSurface Γ)
      (reflectingPSL (a i)) (reflectingPSL (a l))) := by
    intro i l hne he
    exact hPair hne ((reflected_cuspConj_iff Γ _ _ (hMem i) (hMem l)).mp he)
  have hQ := truncate_oriented_classes S Z σ k d L t B (reflectedSurface Γ)
    (fun i => reflectingPSL (a i)) hDis Q (fun i hi =>
      ((intrinsicRootFrickeWaist_iff_oriented S Z σ k d L t B Γ (a i)).mp (hA i)).resolve_left
        (Finset.mem_filter.mp hi).2)
  have hCard : P.card+Q.card = j := by
    dsimp only [P,Q]
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]
  rw [←hCard]
  exact add_le_add hP hQ

theorem intrinsicRootFrickeWaistCount_le_reflectedMajorant (Γ : SurfaceGroup) :
    intrinsicRootFrickeWaistCount S Z σ k d L t B Γ ≤ reflectedFrickeRootMajorant S Z σ k d L t B Γ := by
  apply csSup_le
  · exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · exact fun _ h => intrinsicWitness_count_bound S Z σ k d L t B Γ h

private theorem le_intrinsic_count_of_witness (Γ : SurfaceGroup) {j : ℕ}
    (h : hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B Γ j) :
    j ≤ intrinsicRootFrickeWaistCount S Z σ k d L t B Γ := by
  let T := {i : ℕ | hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B Γ i}
  have hT : j ∈ T := h
  exact le_csSup (⟨_,fun _ h' => intrinsicWitness_count_bound S Z σ k d L t B Γ h'⟩ : BddAbove T) hT

/-- Each orientation is bounded by the same physical count, so the sum
costs at most twice that count. -/
theorem reflectedMajorant_le_twice_intrinsicRootFrickeWaistCount (Γ : SurfaceGroup) :
    reflectedFrickeRootMajorant S Z σ k d L t B Γ ≤ 2*intrinsicRootFrickeWaistCount S Z σ k d L t B Γ := by
  have hDirect : rootFrickeScreenedWaistCount S Z σ k d L t B Γ ≤
      intrinsicRootFrickeWaistCount S Z σ k d L t B Γ := by
    obtain ⟨a,hA,hPair⟩ := (le_rootFrickeScreenedWaistCount_iff S Z σ k d L t B Γ _).mp le_rfl
    apply le_intrinsic_count_of_witness
    exact ⟨a,fun i => (intrinsicRootFrickeWaist_iff_oriented S Z σ k d L t B Γ (a i)).mpr (Or.inl (hA i)),
      hPair⟩
  have hRef : rootFrickeScreenedWaistCount S Z σ k d L t B (reflectedSurface Γ) ≤
      intrinsicRootFrickeWaistCount S Z σ k d L t B Γ := by
    let H := reflectedSurface Γ
    obtain ⟨a,hA,hPair⟩ := (le_rootFrickeScreenedWaistCount_iff S Z σ k d L t B H _).mp le_rfl
    have hMem (i) : a i ∈ H.val.group := by
      obtain ⟨_,p,hP,_⟩ := hA i
      have h := p.property.1
      rwa [hP] at h
    apply le_intrinsic_count_of_witness
    refine ⟨fun i => reflectingPSL (a i),?_ ,fun i l hne he => hPair hne ?_⟩
    · intro i
      apply (intrinsicRootFrickeWaist_iff_oriented S Z σ k d L t B Γ _).mpr
      right
      rw [reflectingPSL_involutive]
      exact hA i
    · have hG := (reflected_cuspConj_iff H _ _ (hMem i) (hMem l))
      rw [show reflectedSurface H = Γ from reflectedSurface_involutive Γ] at hG
      exact hG.mp he
  calc
    _ ≤ _ + _ := add_le_add hDirect hRef
    _ = _ := (two_mul _).symm

theorem le_intrinsicRootFrickeWaistCount_iff (Γ : SurfaceGroup) (j : ℕ) :
    j ≤ intrinsicRootFrickeWaistCount S Z σ k d L t B Γ ↔
      hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B Γ j := by
  let T := {i : ℕ | hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B Γ i}
  have hN : T.Nonempty := ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hB : BddAbove T := ⟨_,fun _ h => intrinsicWitness_count_bound S Z σ k d L t B Γ h⟩
  change j ≤ sSup T ↔ j ∈ T
  constructor
  · intro h
    obtain ⟨a,hA,hPair⟩ := Nat.sSup_mem hN hB
    let e := Fin.castLE h
    exact ⟨a ∘ e,fun i => hA (e i),fun i l hne =>
      hPair (fun h' => hne (Fin.castLE_injective h h'))⟩
  · exact le_csSup hB

/-- The exact count of physical classes is Borel on the actual group
space. It counts the intersection of the marked screens once. -/
theorem measurable_intrinsicRootFrickeWaistCount
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) :
    Measurable (intrinsicRootFrickeWaistCount S Z σ k d L t B) := by
  have hO := measurableSet_rootFrickeScreenedWaist S Z σ b hb hσ k d L t B
  let f (p : SurfaceGroup × PSL2) := (reflectedSurface p.1,reflectingPSL p.2)
  have hF : Measurable f := (measurable_reflectedSurface.comp measurable_fst).prodMk
    (continuous_reflectingPSL.measurable.comp measurable_snd)
  have hP : MeasurableSet {p : SurfaceGroup × PSL2 | intrinsicRootFrickeWaist S Z σ k d L t B p.1 p.2} := by
    convert hO.union (hO.preimage hF) using 1
    ext p
    exact intrinsicRootFrickeWaist_iff_oriented S Z σ k d L t B p.1 p.2
  have hAt (j : ℕ) : MeasurableSet {Γ : SurfaceGroup |
      hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B Γ j} :=
    measurableSet_pairwise_waist_witnesses (intrinsicRootFrickeWaist S Z σ k d L t B) hP
      (fun _ _ ⟨_,p,he,_⟩ => by have h := p.property.1; rwa [he] at h) j
  apply measurable_to_countable'
  intro j
  have he : {Γ : SurfaceGroup | intrinsicRootFrickeWaistCount S Z σ k d L t B Γ = j} =
    {Γ | hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B Γ j} ∩
      {Γ | ¬hasAtLeastIntrinsicRootFrickeWaists S Z σ k d L t B Γ (j+1)} := by
    ext Γ
    simp only [mem_ofPred_eq,mem_inter_iff,← le_intrinsicRootFrickeWaistCount_iff]
    omega
  change MeasurableSet {Γ : SurfaceGroup | intrinsicRootFrickeWaistCount S Z σ k d L t B Γ = j}
  rw [he]
  exact (hAt j).inter (hAt (j+1)).compl

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
