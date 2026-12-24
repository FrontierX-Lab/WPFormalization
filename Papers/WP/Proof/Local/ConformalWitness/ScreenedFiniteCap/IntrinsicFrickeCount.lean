import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IsometricScreenData
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenCount

/-! All geometric parts of the actual root-in-cap screen are intrinsic.
The remaining compatibility concerns which moduli subsets descend through
orientation-forgetting. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.External.HyperbolicPacking

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

/-- Intrinsic screen membership must survive forgetting orientation. For a
subset of labelled oriented Fricke moduli this is a separate condition on
the subset's unlabelled geometric image. -/
def FrickeScreenIntrinsic : Prop :=
  ∀ (G H : SurfaceGroup) (E : DeckIsometry), IsometricDeckConjugacy G H E →
    (groupInFrickeScreen S Z σ G ↔ groupInFrickeScreen S Z σ H)

theorem isometricDeckConjugacy_symm {Γ Δ : SurfaceGroup} {E : DeckIsometry}
    (h : IsometricDeckConjugacy Γ Δ E) : IsometricDeckConjugacy Δ Γ E.symm := by
  change ((Δ.val.group.map pslToIsometryHom).map (MulAut.conj E.symm).toMonoidHom) = _
  rw [← h, Subgroup.map_map]
  have he : (MulAut.conj E.symm).toMonoidHom.comp (MulAut.conj E).toMonoidHom =
      MonoidHom.id DeckIsometry := by
    apply MonoidHom.ext
    intro f
    change E⁻¹ * (E * f * E⁻¹) * (E⁻¹)⁻¹ = f
    group
  rw [he, Subgroup.map_id]

theorem frickeScreenedSide_isometricWaistSideRoot_of_group_iff
    (k : ℕ) (d L t : ℝ)
    (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E)
    (lΓ : SL2Lift (Deck p.val.1.1)) (lΔ : SL2Lift (Deck Δ))
    (hM : groupInFrickeScreen S Z σ (waistSideGroup (isometricWaistSideRoot p Δ E h)) ↔
      groupInFrickeScreen S Z σ (waistSideGroup p)) :
    frickeScreenedSide S Z σ k d L t (isometricWaistSideRoot p Δ E h) ↔
      frickeScreenedSide S Z σ k d L t p := by
  let Γ := p.val.1.1
  let q := isometricWaistSideRoot p Δ E h
  let a : Deck Γ := ⟨p.val.1.2, p.property.1⟩
  let b := isometricDeckEquiv Γ Δ E h a
  have hW := waistSideGroup_isometricWaistSideRoot p Δ E h
  have hK := hasAtLeastCuspClasses_isometricDeckConjugacy_iff hW k
  have hK' := hasAtLeastCuspClasses_isometricDeckConjugacy_iff hW (k + 1)
  have hP : IsPrimitiveIn Δ.val.group (b : PSL2) ↔ IsPrimitiveIn Γ.val.group p.val.1.2 :=
    primitive_isometricDeckEquiv_iff h a
  have hS := simple_isometricDeckEquiv_iff h a p.property.2.1
  have hSep := waistSeparates_isometricWaistSideRoot p Δ E h
  have hLen := pslWaistLength_isometricDeckEquiv h a p.property.2.1
  have hArea := waistOpenSideArea_isometricWaistSideRoot p Δ E h lΓ lΔ
  have hDepth := groupDeepCusp_isometricDeckConjugacy_iff hW p.val.2 t
  change IsPrimitiveIn Δ.val.group (b : PSL2) ∧ hasSimpleWaistTrace Δ (b : PSL2) ∧
    waistSeparates q ∧ pslWaistLength (b : PSL2) ∈ Icc d L ∧
    (hasAtLeastCuspClasses (waistSideGroup q) k ∧ ¬hasAtLeastCuspClasses (waistSideGroup q) (k + 1)) ∧
    waistOpenSideArea Δ (b : PSL2) (E p.val.2) ≠ ⊤ ∧
    groupInFrickeScreen S Z σ (waistSideGroup q) ∧ ¬groupDeepCusp (waistSideGroup q) (E p.val.2) t ↔ _
  change waistOpenSideArea Δ (b : PSL2) (E p.val.2) =
    waistOpenSideArea Γ p.val.1.2 p.val.2 at hArea
  rw [hP, hS, hSep, hLen, hK, hK', hArea, hM, hDepth]
  rfl

theorem frickeScreenedSide_isometricWaistSideRoot
    (hScreen : FrickeScreenIntrinsic S Z σ) (k : ℕ) (d L t : ℝ)
    (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E)
    (lΓ : SL2Lift (Deck p.val.1.1)) (lΔ : SL2Lift (Deck Δ)) :
    frickeScreenedSide S Z σ k d L t (isometricWaistSideRoot p Δ E h) ↔
      frickeScreenedSide S Z σ k d L t p :=
  frickeScreenedSide_isometricWaistSideRoot_of_group_iff S Z σ k d L t p Δ E h lΓ lΔ
    (hScreen _ _ E (waistSideGroup_isometricWaistSideRoot p Δ E h)).symm

private theorem rootFrickeScreenedWaist_isometricDeckEquiv
    (k : ℕ) (d L t B : ℝ) {Γ Δ : SurfaceGroup} {E : DeckIsometry}
    (hScreen : ∀ G H : SurfaceGroup, IsometricDeckConjugacy G H E →
      (groupInFrickeScreen S Z σ G ↔ groupInFrickeScreen S Z σ H))
    (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) (a : Deck Γ)
    (ha : rootFrickeScreenedWaist S Z σ k d L t B Γ (a : PSL2)) :
    rootFrickeScreenedWaist S Z σ k d L t B Δ (isometricDeckEquiv Γ Δ E h a : PSL2) := by
  obtain ⟨hDisp, ⟨v, hv⟩, hv', hP⟩ := ha
  change v = ((Γ, (a : PSL2)), UpperHalfPlane.I) at hv'
  subst v
  let p : WaistSideRoot := ⟨((Γ, (a : PSL2)), UpperHalfPlane.I), hv⟩
  let q := isometricWaistSideRoot p Δ E h
  have hE := dist_isometricDeckEquiv h a UpperHalfPlane.I
  rw [hI] at hE
  have hW := waistSideGroup_isometricWaistSideRoot p Δ E h
  refine ⟨?_, q, ?_, (frickeScreenedSide_isometricWaistSideRoot_of_group_iff S Z σ
    k d L t p Δ E h lΓ lΔ (hScreen _ _ hW).symm).mpr hP⟩
  · change dist UpperHalfPlane.I ((isometricDeckEquiv Γ Δ E h a : PSL2) • UpperHalfPlane.I) ≤ B
    rwa [hE]
  · change ((Δ, (isometricDeckEquiv Γ Δ E h a : PSL2)), E UpperHalfPlane.I) = _
    rw [hI]

private theorem hasAtLeastRootFrickeScreenedWaists_isometricDeckEquiv
    (k : ℕ) (d L t B : ℝ) {Γ Δ : SurfaceGroup} {E : DeckIsometry}
    (hScreen : ∀ G H : SurfaceGroup, IsometricDeckConjugacy G H E →
      (groupInFrickeScreen S Z σ G ↔ groupInFrickeScreen S Z σ H))
    (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) (j : ℕ)
    (hj : hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B Γ j) :
    hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B Δ j := by
  obtain ⟨a, ha, hDistinct⟩ := hj
  have hMem (i : Fin j) : a i ∈ Γ.val.group := by
    obtain ⟨_, p, he, hP⟩ := ha i
    have hp := hP.1
    rw [he] at hp
    exact hp.1
  let A (i : Fin j) : Deck Γ := ⟨a i, hMem i⟩
  refine ⟨fun i => (isometricDeckEquiv Γ Δ E h (A i) : PSL2),
    fun i => rootFrickeScreenedWaist_isometricDeckEquiv S Z σ k d L t B hScreen h hI
      lΓ lΔ (A i) (ha i), ?_⟩
  intro i j hij he
  exact hDistinct hij ((cuspConjugate_isometricDeckEquiv_iff h (A i) (A j)).mp he)

/-- With the intrinsic screen convention, the literal finite-window count
is unchanged by any full pointed conjugacy of the actual surface groups. -/
theorem rootFrickeScreenedWaistCount_eq_of_fixed_pointed_conjugacy
    (k : ℕ) (d L t B : ℝ) {Γ Δ : SurfaceGroup} {E : DeckIsometry}
    (hScreen : ∀ G H : SurfaceGroup, IsometricDeckConjugacy G H E →
      (groupInFrickeScreen S Z σ G ↔ groupInFrickeScreen S Z σ H))
    (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) :
    rootFrickeScreenedWaistCount S Z σ k d L t B Γ =
      rootFrickeScreenedWaistCount S Z σ k d L t B Δ := by
  have hInv := isometricDeckConjugacy_symm h
  have hI' : E.symm UpperHalfPlane.I = UpperHalfPlane.I := by
    apply E.injective
    rw [E.apply_symm_apply, hI]
  have hScreen' (G H : SurfaceGroup) (h' : IsometricDeckConjugacy G H E.symm) :
      groupInFrickeScreen S Z σ G ↔ groupInFrickeScreen S Z σ H := by
    have he : IsometricDeckConjugacy H G E := by
      simpa only [IsometryEquiv.symm_symm] using isometricDeckConjugacy_symm h'
    exact (hScreen H G he).symm
  apply congrArg sSup
  ext j
  exact ⟨hasAtLeastRootFrickeScreenedWaists_isometricDeckEquiv S Z σ k d L t B
      hScreen h hI lΓ lΔ j,
    hasAtLeastRootFrickeScreenedWaists_isometricDeckEquiv S Z σ k d L t B
      hScreen' hInv hI' lΔ lΓ j⟩

theorem rootFrickeScreenedWaistCount_eq_of_full_pointed_conjugacy
    (hScreen : FrickeScreenIntrinsic S Z σ) (k : ℕ) (d L t B : ℝ)
    {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)
    (hI : E UpperHalfPlane.I = UpperHalfPlane.I)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) :
    rootFrickeScreenedWaistCount S Z σ k d L t B Γ =
      rootFrickeScreenedWaistCount S Z σ k d L t B Δ :=
  rootFrickeScreenedWaistCount_eq_of_fixed_pointed_conjugacy S Z σ k d L t B
    (fun G H => hScreen G H E) h hI lΓ lΔ

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
