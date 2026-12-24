import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyFrickeBall
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeBall

/-! The exact nearby-waist observation of (X.1) on the physical isometry
image of the compact Fricke screen, including roots outside the cap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel WP.V5.Local.Joint
open WP.V5.Local.BallBorel WP.V5.Local.Statements WP.V5.Stage1 WP.V5.MeasuredGeometry
open WP.External.HyperbolicPacking WP.V5.Local.WindowGroup

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))
  (k : ℕ) (d L t R₁ ε : ℝ)

section Count

/-- A genuinely nearby waist admitting an interior retained probe in the
physical isometry image of the screen. -/
def nearbyIntrinsicFrickeWaist (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  ∃ p : WaistSideRoot, p.val.1 = (Γ,a) ∧ intrinsicFrickeScreenedSide S Z σ k d L t p ∧
    waistAxisCloseToProbe R₁ ε p.val.2 a

private theorem waistAxisCloseToProbe_isometric {Γ Δ : SurfaceGroup} {E : DeckIsometry}
    (h : IsometricDeckConjugacy Γ Δ E) (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (a : Deck Γ) (hAx : IsAxial (a : PSL2)) (x : ℍ)
    (hNear : waistAxisCloseToProbe R₁ ε x a) :
    waistAxisCloseToProbe R₁ ε (E x) (isometricDeckEquiv Γ Δ E h a : PSL2) := by
  obtain ⟨u,⟨hu,huR⟩,hDist⟩ := hNear
  refine ⟨E u,⟨?_,?_⟩,?_⟩
  · rw [axisSet_isometricDeckEquiv h a hAx]
    exact mem_image_of_mem E hu
  · change dist u UpperHalfPlane.I ≤ R₁ at huR
    change dist (E u) UpperHalfPlane.I ≤ R₁
    rw [←hI,E.dist_eq]
    exact huR
  · exact (E.dist_eq u x).symm ▸ hDist

private theorem waistAxisCloseToProbe_reflected (p : WaistSideRoot)
    (hNear : waistAxisCloseToProbe R₁ ε p.val.2 p.val.1.2) :
    waistAxisCloseToProbe R₁ ε (reflectedWaistSideRoot p).val.2 (reflectedWaistSideRoot p).val.1.2 :=
  waistAxisCloseToProbe_isometric R₁ ε (reflectedSurface_deck_conjugacy p.val.1.1)
    verticalReflectIsometry_fixes_root (⟨p.val.1.2,p.property.1⟩ : Deck p.val.1.1) p.property.2.1 p.val.2 hNear

/-- Nearby membership is visible in either actual marked orientation. -/
theorem nearbyIntrinsicFrickeWaist_iff_oriented (Γ : SurfaceGroup) (a : PSL2) :
    nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε Γ a ↔
      nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε Γ a ∨
        nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε (reflectedSurface Γ) (reflectingPSL a) := by
  have inv (p : WaistSideRoot) : reflectedWaistSideRoot (reflectedWaistSideRoot p) = p := by
    apply Subtype.ext
    rw [reflectedWaistSideRoot_val,reflectedWaistSideRoot_val]
    dsimp only
    rw [reflectingPSL_involutive,reflectedSurface_involutive]
    apply congrArg (Prod.mk p.val.1)
    change UpperHalfPlane.J • (UpperHalfPlane.J • p.val.2) = p.val.2
    rw [smul_smul,←pow_two,UpperHalfPlane.J_sq,one_smul]
  have reflect (p : WaistSideRoot) :
      (reflectedWaistSideRoot p).val.1 =
        (reflectedSurface p.val.1.1,reflectingPSL p.val.1.2) := by rw [reflectedWaistSideRoot_val]
  constructor
  · rintro ⟨p,hP,hScreen,hNear⟩
    rcases (intrinsicFrickeScreenedSide_iff_reflected S Z σ k d L t p).mp hScreen with h | h
    · exact Or.inl ⟨p,hP,h,hNear⟩
    · have hP' : (reflectedWaistSideRoot p).val.1 = (reflectedSurface Γ,reflectingPSL a) := by
        rw [reflect,hP]
      have hNear' : waistAxisCloseToProbe R₁ ε p.val.2 p.val.1.2 := by
        rwa [show p.val.1.2 = a from congrArg Prod.snd hP]
      refine Or.inr ⟨reflectedWaistSideRoot p,hP',h,?_⟩
      rw [←show (reflectedWaistSideRoot p).val.1.2 = reflectingPSL a from congrArg Prod.snd hP']
      exact waistAxisCloseToProbe_reflected R₁ ε p hNear'
  · rintro (⟨p,hP,h,hNear⟩ | ⟨p,hP,h,hNear⟩)
    · exact ⟨p,hP,(intrinsicFrickeScreenedSide_iff_reflected S Z σ k d L t p).mpr (Or.inl h),hNear⟩
    · have hP' : (reflectedWaistSideRoot p).val.1 = (Γ,a) := by
        rw [reflect,hP,reflectedSurface_involutive,reflectingPSL_involutive]
      have hNear' : waistAxisCloseToProbe R₁ ε p.val.2 p.val.1.2 := by
        rwa [show p.val.1.2 = reflectingPSL a from congrArg Prod.snd hP]
      have hBoth : frickeScreenedSide S Z σ k d L t
          (reflectedWaistSideRoot (reflectedWaistSideRoot p)) := by rwa [inv p]
      refine ⟨reflectedWaistSideRoot p,hP',
        (intrinsicFrickeScreenedSide_iff_reflected S Z σ k d L t _).mpr (Or.inr hBoth),?_⟩
      rw [←show (reflectedWaistSideRoot p).val.1.2 = a from congrArg Prod.snd hP']
      exact waistAxisCloseToProbe_reflected R₁ ε p hNear'

private theorem nearbySimpleWaist_of_intrinsicProbe (Γ : SurfaceGroup) (a : PSL2)
    (h : nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε Γ a) :
    nearbySimpleWaist R₁ d L Γ a := by
  obtain ⟨p,hEq,⟨⟨hp,hs,_,hLen,_,_,_⟩,_⟩,u,⟨huA,huR⟩,_⟩ := h
  have ha := p.property.2.1
  rw [hEq] at hp hs ha hLen
  exact ⟨hp,ha,hs,hLen,u,huR,huA⟩

private theorem measurableSet_nearbyIntrinsicFrickeWaist
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (ht : 0 ≤ t) (hε : ε ≤ Real.log 2) :
    MeasurableSet {p : SurfaceGroup × PSL2 |
      nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε p.1 p.2} := by
  let A : Set (SurfaceGroup × PSL2) :=
    {p | nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε p.1 p.2}
  let reflect (p : SurfaceGroup × PSL2) := (reflectedSurface p.1,reflectingPSL p.2)
  have hA : MeasurableSet A := measurableSet_nearbyFrickeScreenedWaist S Z σ b hb hσ k d L t R₁ ε ht hε
  have hMeas : Measurable reflect := (measurable_reflectedSurface.comp measurable_fst).prodMk
    (continuous_reflectingPSL.measurable.comp measurable_snd)
  convert hA.union (hA.preimage hMeas) using 1
  ext p
  exact nearbyIntrinsicFrickeWaist_iff_oriented S Z σ k d L t R₁ ε p.1 p.2

/-- The nearby count uses one copy of each actual unoriented waist. -/
def hasAtLeastNearbyIntrinsicFrickeWaists (Γ : SurfaceGroup) (j : ℕ) : Prop :=
  ∃ a : Fin j → PSL2, (∀ i, nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε Γ (a i)) ∧
    Pairwise (fun i l => ¬cuspConjugate Γ (a i) (a l))

def nearbyIntrinsicFrickeWaistCount (Γ : SurfaceGroup) : ℕ :=
  sSup {j | hasAtLeastNearbyIntrinsicFrickeWaists S Z σ k d L t R₁ ε Γ j}

private theorem hasAtLeastNearbyIntrinsicFrickeWaists_bounded (Γ : SurfaceGroup) (j : ℕ)
    (h : hasAtLeastNearbyIntrinsicFrickeWaists S Z σ k d L t R₁ ε Γ j) :
    j ≤ nearbySimpleWaistCount R₁ d L Γ := by
  obtain ⟨a,ha,h⟩ := h
  exact (le_nearbySimpleWaistCount_iff R₁ d L Γ j).mpr
    ⟨a,fun i => nearbySimpleWaist_of_intrinsicProbe S Z σ k d L t R₁ ε Γ (a i) (ha i),h⟩

theorem le_nearbyIntrinsicFrickeWaistCount_iff (Γ : SurfaceGroup) (j : ℕ) :
    j ≤ nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε Γ ↔
      hasAtLeastNearbyIntrinsicFrickeWaists S Z σ k d L t R₁ ε Γ j := by
  let U := {i | hasAtLeastNearbyIntrinsicFrickeWaists S Z σ k d L t R₁ ε Γ i}
  have hB : BddAbove U := ⟨_,fun i hi => hasAtLeastNearbyIntrinsicFrickeWaists_bounded S Z σ k d L t R₁ ε Γ i hi⟩
  have hN : U.Nonempty := ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  change j ≤ sSup U ↔ j ∈ U
  constructor
  · intro hj
    obtain ⟨a,ha,h⟩ := Nat.sSup_mem hN hB
    let e := Fin.castLE hj
    exact ⟨a ∘ e,fun i => ha (e i),fun i l hin => h (fun eq => hin (Fin.castLE_injective hj eq))⟩
  · exact fun h => le_csSup hB h

theorem nearbyIntrinsicFrickeWaistCount_le_nearbySimpleWaistCount (Γ : SurfaceGroup) :
    nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε Γ ≤ nearbySimpleWaistCount R₁ d L Γ :=
  hasAtLeastNearbyIntrinsicFrickeWaists_bounded S Z σ k d L t R₁ ε Γ _
    ((le_nearbyIntrinsicFrickeWaistCount_iff S Z σ k d L t R₁ ε Γ _).mp le_rfl)

theorem measurable_nearbyIntrinsicFrickeWaistCount
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (ht : 0 ≤ t) (hε : ε ≤ Real.log 2) :
    Measurable (nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε) := by
  apply measurable_to_countable'
  intro j
  have hAtLeast (i : ℕ) : MeasurableSet {Γ : SurfaceGroup |
      hasAtLeastNearbyIntrinsicFrickeWaists S Z σ k d L t R₁ ε Γ i} :=
    measurableSet_pairwise_waist_witnesses (nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε)
      (measurableSet_nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε b hb hσ ht hε)
      (fun H a h => (nearbySimpleWaist_of_intrinsicProbe S Z σ k d L t R₁ ε H a h).1.1) i
  have hEq : {Γ : SurfaceGroup | nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε Γ = j} =
      {Γ : SurfaceGroup | hasAtLeastNearbyIntrinsicFrickeWaists S Z σ k d L t R₁ ε Γ j} \
        {Γ : SurfaceGroup | hasAtLeastNearbyIntrinsicFrickeWaists S Z σ k d L t R₁ ε Γ (j+1)} := by
    ext Γ
    simp only [mem_ofPred_eq, Set.mem_sdiff, ← le_nearbyIntrinsicFrickeWaistCount_iff]
    omega
  change MeasurableSet {Γ : SurfaceGroup | nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε Γ = j}
  rw [hEq]
  exact (hAtLeast j).diff (hAtLeast (j+1))

private theorem nearIntrinsicProbe_of_pointed_conjugacy
    {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ))
    (a : Deck Γ) (ha : nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε Γ (a : PSL2)) :
    nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε Δ (isometricDeckEquiv Γ Δ E h a : PSL2) := by
  obtain ⟨p,hP,hScreen,hNear⟩ := ha
  obtain ⟨⟨⟨G,b⟩,x⟩,hp⟩ := p
  change (G,b) = (Γ,(a : PSL2)) at hP
  have hG : G = Γ := congrArg Prod.fst hP
  have hb : b = (a : PSL2) := congrArg Prod.snd hP
  subst G
  subst b
  let p : WaistSideRoot := ⟨((Γ,(a : PSL2)),x),hp⟩
  let q := isometricWaistSideRoot p Δ E h
  exact ⟨q,rfl,(intrinsicFrickeScreenedSide_isometric_iff S Z σ k d L t p Δ E h lΓ lΔ).mpr hScreen,
    waistAxisCloseToProbe_isometric R₁ ε h hI a hp.2.1 x hNear⟩

/-- The actual count on an intrinsic screen keeps its value under a
full pointed physical isometry, including a reflection. -/
theorem nearbyIntrinsicFrickeWaistCount_eq_of_full_pointed_conjugacy
    {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) :
    nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε Γ =
      nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε Δ := by
  have hMono {G H : SurfaceGroup} {e : DeckIsometry} (hG : IsometricDeckConjugacy G H e)
      (hi : e UpperHalfPlane.I = UpperHalfPlane.I)
      (lG : SL2Lift (Deck G)) (lH : SL2Lift (Deck H)) (j : ℕ)
      (hAt : hasAtLeastNearbyIntrinsicFrickeWaists S Z σ k d L t R₁ ε G j) :
      hasAtLeastNearbyIntrinsicFrickeWaists S Z σ k d L t R₁ ε H j := by
    obtain ⟨a,ha,hSep⟩ := hAt
    let A (i : Fin j) : Deck G := ⟨a i,
      (nearbySimpleWaist_of_intrinsicProbe S Z σ k d L t R₁ ε G (a i) (ha i)).1.1⟩
    refine ⟨fun i => (isometricDeckEquiv G H e hG (A i) : PSL2),
      fun i => nearIntrinsicProbe_of_pointed_conjugacy S Z σ k d L t R₁ ε
        hG hi lG lH (A i) (ha i),fun i l hil he => hSep hil ?_⟩
    exact (cuspConjugate_isometricDeckEquiv_iff hG (A i) (A l)).mp he
  have hI' : E.symm UpperHalfPlane.I = UpperHalfPlane.I := by
    apply E.injective
    rw [E.apply_symm_apply,hI]
  apply congrArg sSup
  ext j
  exact ⟨hMono h hI lΓ lΔ j,hMono (isometricDeckConjugacy_symm h) hI' lΔ lΓ j⟩

/-- Every genuinely nearby cap in the physical image of the compact screen
has a retained probe of the same unoriented waist class. -/
theorem nearby_intrinsic_fricke_probe_of_original_cap
    (ht : 0 ≤ t) (hε : 0 < ε) (hLog : ε ≤ Real.log 2)
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hScreen : intrinsicFrickeScreenedSide S Z σ k d L t p)
    (u : ℍ) (huA : u ∈ axisSet p.val.1.2) (huR : u ∈ closedBall UpperHalfPlane.I R₁) :
    ∃ a : PSL2, nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε p.val.1.1 a ∧
      cuspConjugate p.val.1.1 p.val.1.2 a := by
  let T := groupInIntrinsicFrickeScreen S Z σ
  have hForm (q : WaistSideRoot) : capSideScreen T k d L t q ↔
      intrinsicFrickeScreenedSide S Z σ k d L t q :=
    ⟨fun ⟨hp,hs,hSep,hL,hC,hA,hF,hT⟩ => ⟨⟨hp,hs,hSep,hL,hC,hA,hT⟩,hF⟩,
      fun ⟨⟨hp,hs,hSep,hL,hC,hA,hT⟩,hF⟩ => ⟨hp,hs,hSep,hL,hC,hA,hF,hT⟩⟩
  obtain ⟨a,⟨q,hq,hCap,hNear⟩,hClass⟩ :=
    nearby_cap_screen_probe_of_original_cap T k d L t R₁ ε ht hε hLog
      (fun q Δ E h lq lΔ hC =>
        (hForm _).mpr ((intrinsicFrickeScreenedSide_isometric_iff S Z σ k d L t q Δ E h lq lΔ).mpr
          ((hForm q).mp hC))) p l ((hForm p).mpr hScreen) u huA huR
  exact ⟨a,⟨q,hq,(hForm q).mp hCap,hNear⟩,hClass⟩

end Count

theorem nearby_intrinsic_fricke_count_eq_fullWindow
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (k : ℕ) (d L t R₁ D ε : ℝ) (hD : 0 ≤ D) (hL : 0 < L)
    (ht : 0 ≤ t) (hε : ε ≤ 1/4)
    (hWidth : ε ≤ Real.arsinh (1/Real.sinh (L/2)))
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D) :
    nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε Γ =
      nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε
        (fullWindowSurface Γ (retainedCapWindow (R₁+D) L)) := by
  let N := retainedCapWindow (R₁+D) L
  let K := fullWindowSurface Γ N
  let T (G : SurfaceGroup) (a : PSL2) := nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε G a
  have hNear (a : PSL2) : T Γ a ↔ T K a := by
    have oriented (G : SurfaceGroup) (lG : SL2Lift (Deck G)) (b : PSL2) :
        nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε G b ↔
        nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε (fullWindowSurface G N) b :=
      ⟨nearby_fricke_screened_waist_reconstructs S Z σ G lG k d L t R₁ D ε
        hD hL ht hε hWidth hBound b,
        nearby_fricke_screened_waist_extends S Z σ G lG k d L t R₁ D ε
        hD hL ht hε hWidth hBound b⟩
    let Γ' := reflectedSurface Γ
    let l' := CoherentLift.classicalLift Γ'.val.group Γ'.property.2
    have hRef := oriented Γ' l' (reflectingPSL a)
    rw [show Γ' = reflectedSurface Γ from rfl,reflectedSurface_fullWindowSurface] at hRef
    change nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε Γ a ↔
      nearbyIntrinsicFrickeWaist S Z σ k d L t R₁ ε K a
    rw [nearbyIntrinsicFrickeWaist_iff_oriented,nearbyIntrinsicFrickeWaist_iff_oriented]
    exact or_congr (oriented Γ l a) hRef
  have hClass (a b : PSL2) (ha : T Γ a) (hb : T Γ b) :
      cuspConjugate K a b ↔ cuspConjugate Γ a b := by
    obtain ⟨hp,⟨f,hf,P,hP,hF⟩,hs,hLen,x,hx,hxA⟩ :=
      nearbySimpleWaist_of_intrinsicProbe S Z σ k d L t R₁ ε Γ a ha
    obtain ⟨_,_,_,_,y,hy,hyA⟩ :=
      nearbySimpleWaist_of_intrinsicProbe S Z σ k d L t R₁ ε Γ b hb
    have hPL := (pslWaistLength_eq_period a f hf P hP hF).symm.trans_le hLen.2
    have hN := le_retainedCapWindow (R₁+D) L
    exact waist_cuspConjugate_agrees_of_fullWindow Γ K (fullWindowSurface_le Γ N)
      N (fullWindowSurface_window_eq Γ N) a b hp.1 hs f hf P hP hF R₁ R₁
      x y hxA hyA (by simpa only [mem_closedBall,dist_comm] using hx)
      (by simpa only [mem_closedBall,dist_comm] using hy)
      (by change _ ≤ (N : ℝ) at hN; linarith only [hN,hPL,hD,hL])
  apply congrArg sSup
  ext j
  constructor
  · rintro ⟨a,ha,hSep⟩
    exact ⟨a,fun i => (hNear (a i)).mp (ha i),fun i l hil he =>
      hSep hil ((hClass (a i) (a l) (ha i) (ha l)).mp he)⟩
  · rintro ⟨a,ha,hSep⟩
    have hActual (i : Fin j) : T Γ (a i) := (hNear (a i)).mpr (ha i)
    exact ⟨a,hActual,fun i l hil he =>
      hSep hil ((hClass (a i) (a l) (hActual i) (hActual l)).mpr he)⟩

/-- The exact nearby count is a bounded Borel observable of the actual
pointed metric and area ball, with the printed radius. -/
theorem nearby_intrinsic_fricke_count_has_Borel_ball_observable
    (C : QuotientClassicalGeometry)
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ)
    (k : ℕ) (d L t R₁ D ε : ℝ) (hR : 0 ≤ R₁) (hD : 0 ≤ D) (hL : 0 < L)
    (ht : 0 ≤ t) (hε : ε ≤ 1/4) (hLog : ε ≤ Real.log 2)
    (hWidth : ε ≤ Real.arsinh (1/Real.sinh (L/2)))
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D)
    (r : ℝ≥0) (hr : (r : ℝ) = R₁+D+L+2) :
    ∃ (M : ℕ) (F : CompactGHP → ℕ), Measurable F ∧ (∀ x, F x ≤ M) ∧
      ∀ Γ, F (quotientBall C Γ r) = nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε Γ := by
  obtain ⟨M,hM⟩ := nearbySimpleWaistCount_bound R₁ d L hR hL.le
  have hB (Γ : SurfaceGroup) : nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε Γ ≤ M :=
    (nearbyIntrinsicFrickeWaistCount_le_nearbySimpleWaistCount S Z σ k d L t R₁ ε Γ).trans (hM Γ)
  refine ⟨M,boundedCount_factors_through_quotientBall C r M _
    (measurable_nearbyIntrinsicFrickeWaistCount S Z σ k d L t R₁ ε b hb hσ ht hLog) hB ?_⟩
  intro Γ Δ hQ
  let lΓ := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lΔ := CoherentLift.classicalLift Δ.val.group Δ.property.2
  let N := retainedCapWindow (R₁+D) L
  have hRad : 0 < (r : ℝ) := by linarith only [hr,hR,hD,hL]
  have hN : (N : ℝ) < 2*(r : ℝ) := by
    rw [hr]
    exact retainedCapWindow_lt_twice_radius (R₁+D) L (add_nonneg hR hD) hL.le
  obtain ⟨E,hE,hConj⟩ := compact_quotientBall_recognizes_fullWindow C Γ Δ lΓ lΔ r hRad N hN hQ
  let lΓ' := CoherentLift.restrictLift lΓ (fullWindowSurface Γ N).val.group (fullWindowSurface_le Γ N)
  let lΔ' := CoherentLift.restrictLift lΔ (fullWindowSurface Δ N).val.group (fullWindowSurface_le Δ N)
  have hG := nearby_intrinsic_fricke_count_eq_fullWindow S Z σ Γ lΓ k d L t R₁ D ε hD hL ht hε hWidth hBound
  have hH := nearby_intrinsic_fricke_count_eq_fullWindow S Z σ Δ lΔ k d L t R₁ D ε hD hL ht hε hWidth hBound
  exact hG.trans ((nearbyIntrinsicFrickeWaistCount_eq_of_full_pointed_conjugacy S Z σ k d L t R₁ ε
    hConj hE lΓ' lΔ').trans hH.symm)

open WP.V5.Local.WPSource WP.V5.Local.AreaRootedBalls WP.V5.Local.InvariantLaw
open WP.V5.Local.SurfaceRooting WP.External

universe u v w

/-- Compact actual Fricke data give the printed nearby-waist ball
observable with no remaining diameter or probe-width premise. -/
theorem compact_actual_nearby_intrinsic_fricke_screen_has_Borel_ball_observable
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hs) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact τ) (hτ : MeasurableSet τ)
      (k : ℕ) (d L t R₁ : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t) (hR : 0 ≤ R₁) :
    ∃ (D ε : ℝ) (r : ℝ≥0) (M : ℕ) (F : CompactGHP → ℕ),
      0 ≤ D ∧ 0 < ε ∧ ε ≤ Real.log 2 ∧ (r : ℝ) = R₁+D+L+2 ∧
      Measurable F ∧ (∀ x, F x ≤ M) ∧
      ∀ Γ, F (quotientBall C Γ r) =
        nearbyIntrinsicFrickeWaistCount reference.referencePeripheral Y τ k d L t R₁ ε Γ := by
  obtain ⟨D,hD,hBound⟩ := compact_actual_fricke_screen_retained_bound reference Y τ
    hCompact k d L t hd ht
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators reference
  let w := Real.arsinh (1/Real.sinh (L/2))
  let ε := min (1/4) (min (Real.log 2) w)
  have hw : 0 < w :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos hL)))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (Real.log_pos (by norm_num)) hw)
  have hLog : ε ≤ Real.log 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hWidth : ε ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  let r : ℝ≥0 := ⟨R₁+D+L+2,by positivity⟩
  obtain ⟨M,F,hF,hM,hBall⟩ := nearby_intrinsic_fricke_count_has_Borel_ball_observable
    reference.referencePeripheral Y τ C b hb hτ k d L t R₁ D ε hR hD hL
    ht (min_le_left _ _) hLog hWidth hBound r rfl
  exact ⟨D,ε,r,M,F,hD,hε,hLog,rfl,hF,hM,hBall⟩

/-- On the same original area-rooted WP sequence and limiting IRS, the
nearby screened cap expectations pass at the printed X.1 radius. -/
theorem actual_wp_nearby_intrinsic_fricke_screen_count_mean_tendsto
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
    (B : SourceBundle A hc) {g n : ℕ} {hs₀ : WP.Stable g n}
    (reference : ClassicalWPTypeSource B g n hs₀) (Y : Set (Fin n))
    (τ : Set (TotalModuli reference.referencePeripheral Y)) (C : QuotientClassicalGeometry)
    (hCompact : IsCompact τ) (hτ : MeasurableSet τ)
      (k : ℕ) (d L t R₁ : ℝ) (hd : 0 < d) (hL : 0 < L) (ht : 0 ≤ t) (hR : 0 ≤ R₁)
    (lam : ℝ) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hA : AnnealedAt B C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ j, WP.Stable (gs j) (ns j))
    (hpos : ∀ j, G.wpMeasure (gs j) (ns j) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun j => cuspDensity (gs j) (ns j)) atTop (𝓝 lam)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ Real.log 2 ∧
      Tendsto (fun j => ∫⁻ Γ,
        (nearbyIntrinsicFrickeWaistCount reference.referencePeripheral Y τ k d L t R₁ ε Γ : ℝ≥0∞)
          ∂(surfaceRootedWPLaw B (gs j) (ns j) (hs j))) atTop
        (𝓝 (∫⁻ Γ, (nearbyIntrinsicFrickeWaistCount reference.referencePeripheral Y τ k d L t R₁ ε Γ : ℝ≥0∞) ∂η)) := by
  obtain ⟨D,ε,r,M,F,hD,hε,hLog,hr,hF,hM,hBall⟩ :=
    compact_actual_nearby_intrinsic_fricke_screen_has_Borel_ball_observable reference Y τ C hCompact hτ
      k d L t R₁ hd hL ht hR
  let ν (j : ℕ) := surfaceRootedWPLaw B (gs j) (ns j) (hs j)
  let (j : ℕ) : IsProbabilityMeasure (ν j) :=
    surfaceRootedWPLaw_isProbability B (gs j) (ns j) (hs j) (hpos j)
  let Q (Γ : SurfaceGroup) := quotientBall C Γ r
  let : IsFiniteMeasure (η.map Q) := Measure.isFiniteMeasure_map η Q
  let (j : ℕ) : IsFiniteMeasure ((ν j).map Q) := Measure.isFiniteMeasure_map (ν j) Q
  have hTV := hA.2 gs ns hs hpos hg hDensity r
  simp only [wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] at hTV
  have h := WP.V5.Local.ConformalWitness.BadCapMultiplicity.bounded_count_mean_tendsto_of_totalVariation
    F hF M hM (η.map Q) (fun j => (ν j).map Q) hTV
  have hF' : Measurable (fun b => (F b : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp hF
  refine ⟨ε,hε,hLog,?_⟩
  simpa only [lintegral_map hF' (measurable_quotientBall C r),Q,hBall] using h

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
