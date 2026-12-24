import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCapStarLaw
import Papers.WP.Proof.Critical.TrueCutRecording.Finite
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The geometric star moments and the original marked screen count
finite native tuples on the same parent. A one-edge tuple determines
its literal waist and its unique native star descriptor. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (W : ℝ) (X : G.Moduli g n (fun _=>0))

/-- The finite actual ordered tuples with the specified lift and cusp labels. -/
abbrev NativePlanarStarCandidatesAtLift (k : Fin r → ℕ)
    (lift : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass lift.group) :=
  Σ o : GeneralPlanarStarOrbit T g n r k,
    {σ : Window (A.model g n X) r W // Nonempty
      ((descriptor (A.model g n X) (hc g n X) lift labels σ).Isomorphism (T.cut o.val))}

/-- The same finite actual ordered tuples that enter the native star law. -/
abbrev NativePlanarStarCandidates (k : Fin r → ℕ) :=
  NativePlanarStarCandidatesAtLift A hc T W X k (chosenSourceLift (A.model g n X).surface) (β X)

theorem native_planar_star_window_count_eq_card (k : Fin r → ℕ) :
    nativePlanarStarWindowCount A hc T β k W X =
      (Fintype.card (NativePlanarStarCandidates A hc T β W X k) : ℝ≥0∞) := by
  rw [nativePlanarStarWindowCount,Fintype.card_sigma,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro o _
  unfold trueShapeLengthSum
  rw [tsum_fintype,Fintype.card_subtype,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> norm_num

/-- For the original one-waist window a genuine primitive curve is counted
once. The finite descriptor labels can no longer give multiplicity. -/
theorem native_one_waist_candidate_injective (k : ℕ) :
    Function.Injective (fun s : NativePlanarStarCandidates A hc T β W X (fun _ : Fin 1 => k) =>
      s.2.val.val 0) := by
  rintro ⟨o,⟨σ,hσ⟩⟩ ⟨p,⟨τ,hτ⟩⟩ he
  have hTuple : σ = τ := by
    apply Subtype.ext
    funext i
    rw [Fin.eq_zero i]
    exact he
  subst τ
  have hOrbit : o = p := Subtype.ext (T.cut_classifies o.val p.val ⟨hσ.some.symm.trans hτ.some⟩)
  subst p
  rfl

section CertifiedSource

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W₀) (MI : MirzakhaniIntegration G H T)
  (sourceLabels : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n Y).group)

include Slices MI in
/-- The original ordered star law on the certified physical catalogue. -/
theorem native_planar_star_window_count_law_on_wp_lift (hg : WP.Stable g n)
    (hLabels : WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
      (chosenAmbientWPLift W₀ g n) sourceLabels hg)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) (k : Fin r → ℕ) :
    let Z := fun Y => (Fintype.card (NativePlanarStarCandidatesAtLift A hc T W Y k
      (chosenAmbientWPLift W₀ g n Y) (sourceLabels Y)) : ℝ≥0∞)
    Measurable Z ∧ (∫⁻ Y, Z Y ∂wpProbability G g n) =
      ∫⁻ Y, generalPlanarStarWindowSum T g n r k (pantsWindowTest (fun _ => Icc 0 W)) Y
        ∂wpProbability G g n := by
  intro Z
  have hCount : nativePlanarStarWindowCount A hc T sourceLabels k W = Z :=
    funext fun Y => native_planar_star_window_count_eq_card A hc T sourceLabels W Y k
  rw [← hCount]
  exact native_planar_star_window_count_law A hc T sourceLabels W₀ Slices MI hg hLabels h11 h20 k W

include Slices MI in
/-- The same one-waist window intensity, including each physical candidate once. -/
theorem native_one_waist_window_count_law_on_wp_lift (hg : WP.Stable g n) (hg₁ : 1 ≤ g)
    (hLabels : WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
      (chosenAmbientWPLift W₀ g n) sourceLabels hg)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) (k : ℕ) :
    let Z := fun Y => (Fintype.card (NativePlanarStarCandidatesAtLift A hc T W Y
      (fun _ : Fin 1 => k) (chosenAmbientWPLift W₀ g n Y) (sourceLabels Y)) : ℝ≥0∞)
    Measurable Z ∧ (∫⁻ Y, Z Y ∂wpProbability G g n) =
      ∫⁻ Y, (H.planarCount Y k W : ℝ≥0∞) ∂wpProbability G g n := by
  intro Z
  have hCount : nativePlanarStarWindowCount A hc T sourceLabels (fun _ : Fin 1 => k) W = Z :=
    funext fun Y => native_planar_star_window_count_eq_card A hc T sourceLabels W Y (fun _ => k)
  rw [← hCount]
  exact native_one_waist_window_count_law A hc T sourceLabels W₀ Slices MI hg hg₁ hLabels h11 h20 k W

end CertifiedSource

variable {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W₀)

def nativeRejectedCapCandidatesAtLift (k : ℕ)
    (lift : ∀ Y : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n Y).surface))
    (labels : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (lift Y).group)
    (F : ∀ o : OriginalCapOrbit T (g := g) (n := n) (k := k),
      OriginalCapChildFamilyAtLift T (hc := hc) W lift labels o)
    (E : ∀ o : OriginalCapOrbit T (g := g) (n := n) (k := k), ∀ x : PositiveLengths 1,
      Set (OriginalCapFibre T o x)) :
    Finset (NativePlanarStarCandidatesAtLift A hc T W X (fun _ : Fin 1 => k) (lift X) (labels X)) :=
  Finset.univ.filter fun s =>
    F s.1 ⟨X, s.2⟩ (originalCapOrbitChild T s.1) ∈
      E s.1 (actualLengthsAtLift A hc lift labels (T.cut s.1.val) W ⟨X, s.2⟩)

/-- Exactly the rejected genuine one-waist candidates. This is the same
finite enumeration as P.2, with the physical marked screen from P.3. -/
def nativeRejectedCapCandidates (k : ℕ)
    (F : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), OriginalCapChildFamily T (hc:=hc) W β o)
    (E : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), ∀ x : PositiveLengths 1,
      Set (OriginalCapFibre T o x)) :
    Finset (NativePlanarStarCandidates A hc T β W X (fun _ : Fin 1 => k)) :=
  Finset.univ.filter fun s =>
    F s.1 ⟨X,s.2⟩ (originalCapOrbitChild T s.1) ∈ E s.1 (actualLengths A hc β (T.cut s.1.val) W ⟨X,s.2⟩)

/-- The P.3 expectation really counts rejected caps in the finite native
catalogue used for P.2. In particular this permits exact deletion. -/
theorem original_marked_bad_count_eq_native_rejects (k : ℕ)
    (F : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), OriginalCapChildFamily T (hc:=hc) W β o)
    (E : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), ∀ x : PositiveLengths 1,
      Set (OriginalCapFibre T o x)) :
    originalMarkedBadCapCount T Slices W β F E X =
      ((nativeRejectedCapCandidates A hc T β W X k F E).card : ℝ≥0∞) := by
  rw [originalMarkedBadCapCount,nativeRejectedCapCandidates,Finset.card_eq_sum_ones,Nat.cast_sum,
    Finset.sum_filter,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro o _
  unfold trueShapeSum
  rw [tsum_fintype]
  let J := fun σ : Window (A.model g n X) 1 W => Nonempty
    ((descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface) (β X) σ).Isomorphism
      (T.cut o.val))
  let f (σ : Window (A.model g n X) 1 W) : ℝ≥0∞ := if h : J σ then
    badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (E o)
      (decode A hc β (T.cut o.val) W W₀ Slices (T.cut_stable o.val) (F o) ⟨X,σ,h⟩)
    else 0
  change ∑ σ, f σ = _
  calc
    _ = ∑ σ ∈ Finset.univ.filter J, f σ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro σ _
      change f σ = (if J σ then f σ else 0)
      by_cases h : J σ
      · rw [ite_eq_left h]
      · simp [f,h]
    _ = ∑ σ : Subtype J, f σ.val :=
      Finset.sum_subtype (Finset.univ.filter J)
        (fun σ => by
          change σ ∈ Finset.univ.filter J ↔ J σ
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]) f
    _ = _ := by
      apply Finset.sum_congr rfl
      rintro ⟨σ,hσ⟩ _
      simp [f,hσ,badCutChildTest,decode,Set.indicator]
      rfl


/-- An invariant measurable null error on the true cut fibres changes
none of the finitely many actual caps of a WP surface almost surely. -/
theorem original_native_marked_bad_count_ae_eq {ι : Type} [Fintype ι]
    (k : ι → ℕ) (L : ι → ℝ) (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hs : WP.Stable g n) (hLabels : SourceLabelsAgree A hc β W₀ hs)
    (F : ∀ j : ι, ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k j),
      OriginalCapChildFamily T (hc:=hc) (L j) β o)
    (E₁ E₂ N : ∀ j : ι, ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k j),
      ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
    (hFam : ∀ j o, PointwiseReindexedFamily A hc β (T.cut o.val) (L j)
      W₀ Slices (T.cut_stable o.val) (F j o))
    (hSub : ∀ j o x, E₁ j o x ⊆ E₂ j o x)
    (hGap : ∀ j o x, E₂ j o x \ E₁ j o x ⊆ N j o x)
    (hMeasN : ∀ j o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
      (originalCapOrbitChild T o) (N j o)))
    (hInvN : ∀ j o, InvariantObservable W₀ Slices (T.cut o.val) (T.cut_stable o.val)
      (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (N j o)))
    (hNull : ∀ j o, ∀ᵐ x ∂positiveWaistWindowMeasure (L j),
      let D := T.cut o.val
      let c := originalCapOrbitChild T o
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) (N j o x) = 0) :
    (fun X : G.Moduli g n (fun _ => 0) =>
      ∑ j, ((nativeRejectedCapCandidates A hc T β (L j) X (k j) (F j) (E₁ j)).card : ℝ≥0∞))
      =ᵐ[wpProbability G g n]
    (fun X : G.Moduli g n (fun _ => 0) =>
      ∑ j, ((nativeRejectedCapCandidates A hc T β (L j) X (k j) (F j) (E₂ j)).card : ℝ≥0∞)) := by
  classical
  have h11 : (g,n) ≠ (1,1) := by intro h; have := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := by intro h; have := congrArg Prod.snd h; omega
  have hZero : ∀ᵐ X ∂wpProbability G g n, ∀ j : ι, ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k j),
      trueShapeSum A hc β (T.cut o.val) (L j) W₀ Slices (T.cut_stable o.val) (F j o)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (N j o)) X = 0 := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro o
    exact original_bad_cut_shape_ae_zero Slices (T.cut o.val) (T.cut_stable o.val)
      hs (L j) β (hLabels) h11 h20 (T.cut_connected o.val) (T.cut_euler o.val)
      (F j o) (hFam j o) (originalCapOrbitChild T o) (N j o) (hMeasN j o) (hInvN j o) (hNull j o)
  filter_upwards [hZero] with X hX
  apply Finset.sum_congr rfl
  intro j _
  have hRaw : originalMarkedBadCapCount T Slices (L j) β (F j) (N j) X = 0 := by
    unfold originalMarkedBadCapCount
    exact Finset.sum_eq_zero (fun o _ => hX j o)
  have hEmpty : nativeRejectedCapCandidates A hc T β (L j) X (k j) (F j) (N j) = ∅ := by
    apply Finset.card_eq_zero.mp
    have hCard := (original_marked_bad_count_eq_native_rejects A hc T β (L j) X Slices
      (k j) (F j) (N j)).symm.trans hRaw
    exact_mod_cast hCard
  apply congrArg (fun S : Finset (NativePlanarStarCandidates A hc T β (L j) X
    (fun _ : Fin 1 => k j)) => (S.card : ℝ≥0∞))
  ext s
  simp only [nativeRejectedCapCandidates,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hs
    exact hSub j s.1 _ hs
  · intro hE
    by_contra hFalse
    have hN := hGap j s.1 _ ⟨hE,hFalse⟩
    have hMem : s ∈ nativeRejectedCapCandidates A hc T β (L j) X (k j) (F j) (N j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hN⟩
    rw [hEmpty] at hMem
    exact Finset.notMem_empty _ hMem


end WP.V5.DenseCapCount
