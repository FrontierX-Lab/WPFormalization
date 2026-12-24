import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyFrickeProbes
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyWaistCount

/-! Count the actual unoriented nearby waist classes admitting a
screened probe on the same retained finite side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel WP.V5.Local.Joint

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))
  (k : ℕ) (d L t R₁ ε : ℝ)

theorem nearbySimpleWaist_of_frickeScreenedProbe (Γ : SurfaceGroup) (a : PSL2)
    (h : nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε Γ a) :
    nearbySimpleWaist R₁ d L Γ a := by
  obtain ⟨p,hEq,⟨hp,hs,_,hLen,_,_,_,_⟩,u,⟨huA,huR⟩,_⟩ := h
  have ha := p.property.2.1
  rw [hEq] at hp hs ha hLen
  exact ⟨hp,ha,hs,hLen,u,huR,huA⟩

/-- At least j different actual unoriented near waist classes have an
interior retained probe with their prescribed compact Fricke type. -/
def hasAtLeastNearbyFrickeWaists (Γ : SurfaceGroup) (j : ℕ) : Prop :=
  ∃ a : Fin j → PSL2, (∀ i, nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε Γ (a i)) ∧
    Pairwise (fun i l => ¬cuspConjugate Γ (a i) (a l))

def nearbyFrickeWaistCount (Γ : SurfaceGroup) : ℕ :=
  sSup {j | hasAtLeastNearbyFrickeWaists S Z σ k d L t R₁ ε Γ j}

private theorem hasAtLeastNearbyFrickeWaists_bounded (Γ : SurfaceGroup) (j : ℕ)
    (h : hasAtLeastNearbyFrickeWaists S Z σ k d L t R₁ ε Γ j) :
    j ≤ nearbySimpleWaistCount R₁ d L Γ := by
  obtain ⟨a,ha,h⟩ := h
  exact (le_nearbySimpleWaistCount_iff R₁ d L Γ j).mpr
    ⟨a,fun i => nearbySimpleWaist_of_frickeScreenedProbe S Z σ k d L t R₁ ε Γ (a i) (ha i),h⟩

theorem le_nearbyFrickeWaistCount_iff (Γ : SurfaceGroup) (j : ℕ) :
    j ≤ nearbyFrickeWaistCount S Z σ k d L t R₁ ε Γ ↔
      hasAtLeastNearbyFrickeWaists S Z σ k d L t R₁ ε Γ j := by
  let U := {i | hasAtLeastNearbyFrickeWaists S Z σ k d L t R₁ ε Γ i}
  have hB : BddAbove U := ⟨_,fun i hi => hasAtLeastNearbyFrickeWaists_bounded S Z σ k d L t R₁ ε Γ i hi⟩
  have hN : U.Nonempty := ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  change j ≤ sSup U ↔ j ∈ U
  constructor
  · intro hj
    obtain ⟨a,ha,h⟩ := Nat.sSup_mem hN hB
    let e := Fin.castLE hj
    exact ⟨a ∘ e,fun i => ha (e i),fun i l hin => h (fun eq => hin (Fin.castLE_injective hj eq))⟩
  · exact fun h => le_csSup hB h

theorem nearbyFrickeWaistCount_le_nearbySimpleWaistCount (Γ : SurfaceGroup) :
    nearbyFrickeWaistCount S Z σ k d L t R₁ ε Γ ≤ nearbySimpleWaistCount R₁ d L Γ :=
  hasAtLeastNearbyFrickeWaists_bounded S Z σ k d L t R₁ ε Γ _
    ((le_nearbyFrickeWaistCount_iff S Z σ k d L t R₁ ε Γ _).mp le_rfl)

theorem measurable_nearbyFrickeWaistCount
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (ht : 0 ≤ t) (hε : ε ≤ Real.log 2) :
    Measurable (nearbyFrickeWaistCount S Z σ k d L t R₁ ε) := by
  apply measurable_to_countable'
  intro j
  have hAtLeast (i : ℕ) : MeasurableSet {Γ : SurfaceGroup |
      hasAtLeastNearbyFrickeWaists S Z σ k d L t R₁ ε Γ i} :=
    measurableSet_pairwise_waist_witnesses (nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε)
      (measurableSet_nearbyFrickeScreenedWaist S Z σ b hb hσ k d L t R₁ ε ht hε)
      (fun H a h => (nearbySimpleWaist_of_frickeScreenedProbe S Z σ k d L t R₁ ε H a h).1.1) i
  have hEq : {Γ : SurfaceGroup | nearbyFrickeWaistCount S Z σ k d L t R₁ ε Γ = j} =
      {Γ : SurfaceGroup | hasAtLeastNearbyFrickeWaists S Z σ k d L t R₁ ε Γ j} \
        {Γ : SurfaceGroup | hasAtLeastNearbyFrickeWaists S Z σ k d L t R₁ ε Γ (j+1)} := by
    ext Γ
    simp only [mem_ofPred_eq, mem_sdiff, ← le_nearbyFrickeWaistCount_iff]
    omega
  change MeasurableSet {Γ : SurfaceGroup | nearbyFrickeWaistCount S Z σ k d L t R₁ ε Γ = j}
  rw [hEq]
  exact (hAtLeast j).diff (hAtLeast (j+1))

open WP.External.HyperbolicPacking WP.V5.Stage1

private theorem nearFrickeProbe_of_pointed_conjugacy
    (hIntrinsic : FrickeScreenIntrinsic S Z σ)
    {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ))
    (a : Deck Γ) (ha : nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε Γ (a : PSL2)) :
    nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε Δ (isometricDeckEquiv Γ Δ E h a : PSL2) := by
  obtain ⟨p,hP,hScreen,u,⟨huA,huR⟩,huX⟩ := ha
  obtain ⟨⟨⟨G,b⟩,x⟩,hp⟩ := p
  change (G,b) = (Γ,(a : PSL2)) at hP
  have hG : G = Γ := congrArg Prod.fst hP
  have hb : b = (a : PSL2) := congrArg Prod.snd hP
  subst G
  subst b
  let p : WaistSideRoot := ⟨((Γ,(a : PSL2)),x),hp⟩
  let q := isometricWaistSideRoot p Δ E h
  refine ⟨q,rfl,(frickeScreenedSide_isometricWaistSideRoot S Z σ hIntrinsic
    k d L t p Δ E h lΓ lΔ).mpr hScreen,E u,⟨?_,?_⟩,?_⟩
  · rw [axisSet_isometricDeckEquiv h a hp.2.1]
    exact mem_image_of_mem E huA
  · change dist (E u) UpperHalfPlane.I ≤ R₁
    rw [← hI,E.dist_eq]
    exact huR
  · change dist (E u) (E x) < ε
    rw [E.dist_eq]
    exact huX

/-- The actual count on an intrinsic screen keeps its value under a
full pointed physical isometry, including a reflection. -/
theorem nearbyFrickeWaistCount_eq_of_full_pointed_conjugacy
    (hIntrinsic : FrickeScreenIntrinsic S Z σ)
    {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) :
    nearbyFrickeWaistCount S Z σ k d L t R₁ ε Γ =
      nearbyFrickeWaistCount S Z σ k d L t R₁ ε Δ := by
  have hMono {G H : SurfaceGroup} {e : DeckIsometry} (hG : IsometricDeckConjugacy G H e)
      (hi : e UpperHalfPlane.I = UpperHalfPlane.I)
      (lG : SL2Lift (Deck G)) (lH : SL2Lift (Deck H)) (j : ℕ)
      (hAt : hasAtLeastNearbyFrickeWaists S Z σ k d L t R₁ ε G j) :
      hasAtLeastNearbyFrickeWaists S Z σ k d L t R₁ ε H j := by
    obtain ⟨a,ha,hSep⟩ := hAt
    let A (i : Fin j) : Deck G := ⟨a i,
      (nearbySimpleWaist_of_frickeScreenedProbe S Z σ k d L t R₁ ε G (a i) (ha i)).1.1⟩
    refine ⟨fun i => (isometricDeckEquiv G H e hG (A i) : PSL2),
      fun i => nearFrickeProbe_of_pointed_conjugacy S Z σ k d L t R₁ ε
        hIntrinsic hG hi lG lH (A i) (ha i),fun i l hil he => hSep hil ?_⟩
    exact (cuspConjugate_isometricDeckEquiv_iff hG (A i) (A l)).mp he
  have hI' : E.symm UpperHalfPlane.I = UpperHalfPlane.I := by
    apply E.injective
    rw [E.apply_symm_apply,hI]
  apply congrArg sSup
  ext j
  exact ⟨hMono h hI lΓ lΔ j,hMono (isometricDeckConjugacy_symm h) hI' lΔ lΓ j⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
