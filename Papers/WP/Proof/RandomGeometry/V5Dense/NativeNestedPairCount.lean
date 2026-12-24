import Papers.WP.Proof.RandomGeometry.V5Dense.NativeRetainedPairMean
import Papers.WP.Proof.Critical.TrueCutExpectation.Catalogue

/-! The score-mark pair count on the actual two-waist cut, with the
    original planar sides and the original WP sample. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators Topology
universe u v w z

namespace WP.V5.Stage1.NestedPlanarOrbits
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.V5.AnnularMean
open WP.V5.Stage1.NestedPlanar WP.V5.Stage1.RootedClasses
open WP.V5.Stage1.RootedNonleading WP.V5.Stage1.LogCuspBudget
open WP.V5.Stage1.NestedPlanarRecognition WP.V5.Local.PositiveCutCount WP.V5.DenseGeometry WP.V5.EndpointWaists WP.V5.DenseScales

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
local notation "WP₀" => G.Moduli g n (fun _ => 0)
local notation "B" X:max => A.model g n X
local notation "l" X:max => chosenSourceLift (BorderedGeometry.surface (B X))
local instance (X : WP₀) : DiscreteTopology (l X).group := chosenSourceLift_discrete (B X).surface
local instance (X : WP₀) : IsCancelSMul (l X).group ℍ := chosenSourceLift_free (B X).surface

variable (P) in
/-- Each test refers to the same two actual periods and original labelled
    cusp subsets, in outer to inner order. -/
def nativeNestedPairTest (g : ℕ) (D : MulticurveCutData n 2) (scores marks : Set ℝ) :
    Set (Fin 2 → ℝ) :=
  {x | ∃ U V : Finset (Fin n), D.PlanarSide 0 U ∧ D.PlanarSide 1 V ∧ V ⊂ U ∧
    capScore P g n U.card (x 0) ∈ scores ∧ capScore P g n V.card (x 1) ∈ scores ∧
    capMark g n U.card ∈ marks ∧ capMark g n V.card ∈ marks}

private theorem native_nested_pair_test_measurable (D : MulticurveCutData n 2)
    (scores marks : Set ℝ) (hs : MeasurableSet scores) :
    MeasurableSet (nativeNestedPairTest P g D scores marks) := by
  let E (i : Fin 2) (k : ℕ) := (fun x : Fin 2 → ℝ => capScore P g n k (x i)) ⁻¹' scores
  have hE (i : Fin 2) (k : ℕ) : MeasurableSet (E i k) := by
    apply hs.preimage
    unfold capScore
    exact ((measurable_pi_apply i).const_mul _).div_const _
  have heq : nativeNestedPairTest P g D scores marks =
      ⋃ U : Finset (Fin n), ⋃ V : Finset (Fin n),
        if D.PlanarSide 0 U ∧ D.PlanarSide 1 V ∧ V ⊂ U ∧
            capMark g n U.card ∈ marks ∧ capMark g n V.card ∈ marks then
          E 0 U.card ∩ E 1 V.card else ∅ := by
    ext x
    simp only [nativeNestedPairTest,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨U,V,hU,hV,hsub,hsU,hsV,hmU,hmV⟩
      exact ⟨U,V,by simp [hU,hV,hsub,hmU,hmV,E,hsU,hsV]⟩
    · rintro ⟨U,V,h⟩
      split_ifs at h with hm
      · exact ⟨U,V,hm.1,hm.2.1,hm.2.2.1,h.1,h.2,hm.2.2.2.1,hm.2.2.2.2⟩
      · exact h.elim
  rw [heq]
  apply MeasurableSet.iUnion
  intro U
  apply MeasurableSet.iUnion
  intro V
  split_ifs
  · exact (hE 0 U.card).inter (hE 1 V.card)
  · exact MeasurableSet.empty

private theorem native_nested_pair_test_iso {D D' : MulticurveCutData n 2} (I : D.Isomorphism D')
    (scores marks : Set ℝ) (x : Fin 2 → ℝ) :
    x ∈ nativeNestedPairTest P g D scores marks ↔ x ∈ nativeNestedPairTest P g D' scores marks := by
  unfold nativeNestedPairTest
  simp only [Set.mem_ofPred_eq,I.planarSide]

/-- Every true ordered two-waist cut in the score and mark window with
    nested planar sides appears once. -/
abbrev NativeScoreNestedWindows (X : WP₀) (δ : ℝ) (scores marks : Set ℝ) :=
  {σ : Window (B X) 2 δ //
    (fun i => (B X).curves.length (σ.val i)) ∈
      nativeNestedPairTest P g (descriptor (B X) (hc g n X) (l X) (β X) σ) scores marks}

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- The exact physical score-mark nested count is Borel on the original
    Weil–Petersson sample. -/
theorem native_score_nested_windows_measurable (hg : 3 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (δ : ℝ) (scores marks : Set ℝ) (hs : MeasurableSet scores) :
    Measurable (fun X : WP₀ =>
      (Fintype.card (NativeScoreNestedWindows A hc β X δ scores marks) : ℝ≥0∞)) := by
  let F (o : T.Orbit g n 2) : (Fin 2 → ℝ) → ℝ≥0∞ :=
    (nativeNestedPairTest P g (T.cut o) scores marks).indicator 1
  have hF (o : T.Orbit g n 2) : Measurable (F o) :=
    measurable_const.indicator (native_nested_pair_test_measurable _ _ _ hs)
  have h11 : (g,n) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have := congrArg Prod.snd h; omega
  have hN (X : WP₀) : (Fintype.card (NativeScoreNestedWindows A hc β X δ scores marks) : ℝ≥0∞) =
      ∑ o : T.Orbit g n 2, trueShapeLengthSum A hc β (T.cut o) δ (F o) X := by
    let Data := Σ o : T.Orbit g n 2, {σ : Window (B X) 2 δ //
      Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism (T.cut o)) ∧
      (fun i => (B X).curves.length (σ.val i)) ∈ nativeNestedPairTest P g (T.cut o) scores marks}
    let f : Data → NativeScoreNestedWindows A hc β X δ scores marks := fun q =>
      ⟨q.2.val,(native_nested_pair_test_iso q.2.property.1.some scores marks _).mpr q.2.property.2⟩
    let e : Data ≃ NativeScoreNestedWindows A hc β X δ scores marks := Equiv.ofBijective f (by
      constructor
      · rintro ⟨o,σ⟩ ⟨p,τ⟩ hab
        have hσ : σ.val = τ.val := congrArg Subtype.val hab
        have hOp : o = p := T.cut_classifies _ _
          ⟨σ.property.1.some.symm.trans (hσ ▸ τ.property.1.some)⟩
        subst p
        exact congrArg (Sigma.mk o) (Subtype.ext hσ)
      · rintro ⟨σ,hσ⟩
        obtain ⟨o,⟨I⟩,_⟩ := exists_unique_catalogue A T hc X (β X) σ
        exact ⟨⟨o,⟨σ,⟨I⟩,(native_nested_pair_test_iso I scores marks _).mp hσ⟩⟩,rfl⟩)
    rw [← Fintype.card_congr e]
    change (Fintype.card (Σ o : T.Orbit g n 2, {σ : Window (B X) 2 δ //
      Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism (T.cut o)) ∧
      (fun i => (B X).curves.length (σ.val i)) ∈ nativeNestedPairTest P g (T.cut o) scores marks}) :
      ℝ≥0∞) = _
    rw [Fintype.card_sigma,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro o _
    unfold trueShapeLengthSum
    rw [tsum_fintype,Fintype.card_subtype,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hi : Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism (T.cut o))
    · by_cases hm : (fun i => (B X).curves.length (σ.val i)) ∈
          nativeNestedPairTest P g (T.cut o) scores marks <;> simp [F,hi,hm]
    · simp [hi]
  simp_rw [hN]
  exact Finset.measurable_sum _ fun o _ =>
    (actual_shape_length_weighted_integral A hc T MI W₀ Slices β
      (by unfold WP.Stable; omega) hLabels h11 h20 o δ (F o) (hF o)).1


private theorem catalogue_planar_stable (o : T.Orbit g n 2) (i : Fin 2)
    (U : Finset (Fin n)) (hU : (T.cut o).PlanarSide i U) : 2 ≤ U.card := by
  obtain ⟨V,hV,hzero,hC⟩ := hU
  have hb := planar_side_vertex_budget (T.cut o) (T.cut_stable o) i V hV hzero
  rw [hC] at hb
  have hv := Finset.card_pos.mpr hV.1
  omega

include T in
private theorem native_cut_planar_stable (X : WP₀) {δ : ℝ} (σ : Window (B X) 2 δ)
    (i : Fin 2) (U : Finset (Fin n))
    (hU : (descriptor (B X) (hc g n X) (l X) (β X) σ).PlanarSide i U) :
    2 ≤ U.card := by
  obtain ⟨o,hI,_⟩ := exists_unique_catalogue A T hc X (β X) σ
  exact catalogue_planar_stable T o i U ((hI.some.planarSide i U).mp hU)

/-- A strictly nested pair of original cusp-label sides is the genuine
    outer/inner path on the same two physical waists. -/
theorem original_native_nested_path_of_cut (hg : 17 ≤ g) (X : WP₀) {δ : ℝ}
    (σ : Window (B X) 2 δ) (U V : Finset (Fin n))
    (hU : (descriptor (B X) (hc g n X) (l X) (β X) σ).PlanarSide 0 U)
    (hV : (descriptor (B X) (hc g n X) (l X) (β X) σ).PlanarSide 1 V) (hsub : V ⊂ U) :
    ∃ (a b : ℕ) (p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) (g:=g) (n:=n)),
      1 ≤ a ∧ 2 ≤ b ∧ a+b ≤ n ∧
      p ∈ rootedClassSet T pathSkeleton planarVertices (fun _ => 0) (cuspNumbers n a b) ∧
      Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism (T.cut p.val)) ∧
      b = V.card ∧ a+b = U.card := by
  obtain ⟨o,hIso,_⟩ := exists_unique_catalogue A T hc X (β X) σ
  have h₀ := (hIso.some.planarSide 0 U).mp hU
  have h₁ := (hIso.some.planarSide 1 V).mp hV
  have hVpos : V.Nonempty := Finset.card_pos.mp (by
    have := catalogue_planar_stable T o 1 V h₁
    omega)
  obtain ⟨F,hF,hInner,hOuter⟩ := nested_planar_cut_realization
    (T.cut o) (by omega) (T.cut_connected o) (T.cut_euler o) U V h₀ h₁ hsub hVpos
  let a := cutCuspHistogram F.cusps 1
  let b := cutCuspHistogram F.cusps 2
  let p : RootedOrbits T pathSkeleton planarVertices (fun _ => 0) := ⟨o,F,hF⟩
  obtain ⟨ha,hb,hab⟩ := realized_path_cusp_ranges T o F hF
  exact ⟨a,b,p,ha,hb,hab,realized_path_class_membership T hg o F hF,hIso,hInner,hOuter⟩

/-- A distinct physical nested pair contributes one unit to the real
    two-boundary retained-path statistic. -/
theorem native_score_nested_windows_le_retained (hg : 17 ≤ g) (X : WP₀)
    (τ δ : ℝ) (scores marks : Set ℝ)
    (hbound : ∀ (σ : Window (B X) 2 δ) (i : Fin 2) (U : Finset (Fin n)),
      (descriptor (B X) (hc g n X) (l X) (β X) σ).PlanarSide i U →
      capScore P g n U.card ((B X).curves.length (σ.val i)) ∈ scores →
      (B X).curves.length (σ.val i) ≤ physicalP * τ * ((U.card : ℝ) - 1)) :
    (Fintype.card (NativeScoreNestedWindows A hc β X δ scores marks) : ℝ≥0∞) ≤
      nativeRetainedPairStatistic A hc T β τ δ X := by
  let classes (j k : Fin n) := rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
    (g:=g) (n:=n) (cuspNumbers n (j.val+1) (k.val+2))
  let Ω := Σ j : Fin n, Σ k : Fin n, Σ p : ↥(classes j k),
    {σ : Window (B X) 2 δ //
      Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism (T.cut p.val.val))}
  let wt (w : Ω) : ℝ≥0∞ :=
    if w.1.val+1+(w.2.1.val+2) ≤ n then
      pantsWindowTest (retainedPairWindows τ δ (w.1.val+1) (w.2.1.val+2))
        (fun i => (B X).curves.length (w.2.2.2.val.val i))
    else 0
  let Q := NativeScoreNestedWindows A hc β X δ scores marks
  have hWitness (q : Q) : ∃ w : Ω, w.2.2.2.val = q.val ∧ wt w = 1 := by
    let σ := q.val
    obtain ⟨U,V,hU,hV,hsub,hsU,hsV,_,_⟩ := q.property
    obtain ⟨a,b,p,ha,hb,hab,hp,hIso,hInner,hOuter⟩ :=
      original_native_nested_path_of_cut A hc T β hg X σ U V hU hV hsub
    let j : Fin n := ⟨a-1,by omega⟩
    let k : Fin n := ⟨b-2,by omega⟩
    have hj : j.val+1 = a := by dsimp [j]; omega
    have hk : k.val+2 = b := by dsimp [k]; omega
    have hp' : p ∈ classes j k := by simpa only [classes,hj,hk] using hp
    have hOuterR : (a : ℝ) + (b : ℝ) = (U.card : ℝ) := by exact_mod_cast hOuter
    have hInner' : b = V.card := hInner
    have hPos (i : Fin 2) : 0 ≤ (B X).curves.length (σ.val i) := by
      rw [← primitiveEquiv_length (B X).surface (hc g n X) (B X).curves (l X)]
      exact (Classes.length_pos (l X).group (nativeTuple (B X) (hc g n X) (l X) σ i)).le
    have htest : ∀ i, (B X).curves.length (σ.val i) ∈ retainedPairWindows τ δ a b i := by
      intro i
      fin_cases i
      · change (B X).curves.length (σ.val 0) ∈
          Icc 0 (min δ (physicalP * τ * ((a : ℝ) + (b : ℝ) - 1)))
        exact ⟨hPos 0,le_min (σ.property.2.2.2 0)
          (by simpa only [hOuterR] using hbound σ 0 U hU hsU)⟩
      · change (B X).curves.length (σ.val 1) ∈
          Icc 0 (min δ (physicalP * τ * ((b : ℝ) - 1)))
        exact ⟨hPos 1,le_min (σ.property.2.2.2 1)
          (by simpa only [hInner'] using hbound σ 1 V hV hsV)⟩
    refine ⟨⟨j,k,⟨p,hp'⟩,⟨σ,hIso⟩⟩,rfl,?_⟩
    dsimp only [wt]
    rw [hj,hk,ite_eq_left hab]
    exact ite_eq_left htest
  choose f hf hUnit using hWitness
  have hfInj : Function.Injective f := by
    intro q q' h
    exact Subtype.ext ((hf q).symm.trans
      ((congrArg (fun w : Ω => w.2.2.2.val) h).trans (hf q')))
  have hSum : ∑' w : Ω, wt w = nativeRetainedPairStatistic A hc T β τ δ X := by
    unfold Ω nativeRetainedPairStatistic nativePathPairStatistic
    rw [ENNReal.tsum_sigma',tsum_fintype]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.tsum_sigma',tsum_fintype]
    apply Finset.sum_congr rfl
    intro k _
    rw [ENNReal.tsum_sigma',tsum_fintype]
    by_cases hv : j.val+1+(k.val+2) ≤ n
    · simp only [wt,ite_eq_left hv]
      apply Finset.sum_congr rfl
      intro p _
      unfold trueShapeLengthSum
      exact (tsum_subtype
        {σ : Window (B X) 2 δ |
          Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism (T.cut p.val.val))}
        (fun σ => pantsWindowTest (retainedPairWindows τ δ (j.val+1) (k.val+2))
          (fun i => (B X).curves.length (σ.val i)))).trans
        (tsum_congr (fun σ => by
          by_cases hI : Nonempty ((descriptor (B X) (hc g n X) (l X) (β X) σ).Isomorphism
              (T.cut p.val.val)) <;> simp [hI]))
    · simp [wt,hv]
  calc
    (Fintype.card Q : ℝ≥0∞) = ∑' _q : Q, (1 : ℝ≥0∞) := by simp [tsum_fintype]
    _ = ∑' q : Q, wt (f q) := by simp only [hUnit]
    _ ≤ ∑' w : Ω, wt w := ENNReal.tsum_comp_le_tsum_of_injective hfInj wt
    _ = _ := hSum


open WP.V5.DenseCapCount WP.V5.DenseShifts

include Slices MI in
/-- Lemma 18.2's second conclusion on the very same native primitives
    and cusp labels as its point process. The fixed finite length box
    eventually captures every original pair in the given window. -/
theorem original_native_marked_cap_nested_mean_le
    (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (β : ∀ g (X : G.Moduli g (ng g) (fun _ => 0)), Fin (ng g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (ng g) X).surface).group)
    (hLabels : ∀ g (hs : WP.Stable g (ng g)), SourceLabelsAgree A hc (β g) W₀ hs)
    (scores marks : Set ℝ) (hs : MeasurableSet scores) (W M : ℝ) (hW : 0 ≤ W)
    (hsup : scores ⊆ Iic W) (hmsup : marks ⊆ Iic M) :
    let δ := min 1 (Real.arsinh 1)
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ g in atTop,
      Measurable (fun X : G.Moduli g (ng g) (fun _ => 0) =>
        (Fintype.card (NativeScoreNestedWindows A hc (β g) X δ scores marks) : ℝ≥0∞)) ∧
      (∫⁻ X : G.Moduli g (ng g) (fun _ => 0),
        (Fintype.card (NativeScoreNestedWindows A hc (β g) X δ scores marks) : ℝ≥0∞)
          ∂wpProbability G g (ng g)) ≤ ENNReal.ofReal (K * denseEta g (ng g)) ∧
      ∀ (X : G.Moduli g (ng g) (fun _ => 0)) (v : Fin 2 → (A.model g (ng g) X).curves.Primitive),
        (∃ σ : NativeScoreNestedWindows A hc (β g) X δ scores marks, σ.val.val = v) ↔
        ∃ (L : ℝ) (σ : NativeScoreNestedWindows A hc (β g) X L scores marks), σ.val.val = v := by
  intro δ
  let R := W / physicalP
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hR : 0 ≤ R := div_nonneg hW hP.le
  have hδpos : 0 < δ := lt_min zero_lt_one (Real.arsinh_pos_iff.mpr zero_lt_one)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  obtain ⟨K,hK,hmean⟩ := actual_retained_pair_mean_paper_scale T MI ng hn
  refine ⟨K*(R^4+1),by positivity,?_⟩
  have hwindow := (subcubic_physical_waist_zero P ng hn hsub W M).eventually_lt_const hδpos
  filter_upwards [hmean,hwindow,eventually_ge_atTop (17 : ℕ),
    (dense_cusps_tendsto ng hn).eventually_ge_atTop 2] with g hMean hWindow hg hng
  have h1 : 1 ≤ g := by omega
  obtain ⟨_,he,_,_,hS⟩ := dense_parameters_positive P g (ng g) h1 hng
  let τ := R / denseS P g (ng g)
  have hBound (X : G.Moduli g (ng g) (fun _ => 0)) {L : ℝ} (σ : Window (A.model g (ng g) X) 2 L)
      (i : Fin 2) (U : Finset (Fin (ng g)))
      (hU : (descriptor (A.model g (ng g) X) (hc g (ng g) X) (chosenSourceLift (A.model g (ng g) X).surface) (β g X) σ).PlanarSide i U)
      (hScore : capScore P g (ng g) U.card ((A.model g (ng g) X).curves.length (σ.val i)) ∈ scores) :
      (A.model g (ng g) X).curves.length (σ.val i) ≤ capScoreRadius P g (ng g) U.card W := by
    exact (capScore_le_iff_length_le P h1 hng
      (native_cut_planar_stable A hc T (β g) X σ i U hU) W _).mp (hsup hScore)
  refine ⟨native_score_nested_windows_measurable A hc T (β g) W₀ Slices MI
    (by omega) hng (hLabels g _) δ scores marks hs,?_,?_⟩
  · have hdom (X : G.Moduli g (ng g) (fun _ => 0)) :
        (Fintype.card (NativeScoreNestedWindows A hc (β g) X δ scores marks) : ℝ≥0∞) ≤
          nativeRetainedPairStatistic A hc T (β g) τ δ X := by
      apply native_score_nested_windows_le_retained A hc T (β g) hg X τ δ scores marks
      intro σ i U hU hScore
      refine (hBound X σ i U hU hScore).trans_eq ?_
      dsimp [capScoreRadius,τ,R]
      field_simp [hP.ne',hS.ne']
    apply (lintegral_mono hdom).trans
    rw [(native_retained_pair_statistic_lintegral_eq A hc T (β g) W₀ Slices MI
      (by omega) hng (hLabels g _) τ δ).2]
    refine (hMean R δ hR hδpos.le hδ₁).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hη : 0 ≤ denseEta g (ng g) :=
      inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg he.le _))
    nlinarith [mul_nonneg hK.le hη]
  · intro X v
    refine ⟨fun ⟨σ,hσ⟩ => ⟨δ,σ,hσ⟩,?_⟩
    rintro ⟨L,σ,hv⟩
    obtain ⟨U,V,hU,hV,hstrict,hsU,hsV,hmU,hmV⟩ := σ.property
    have hLength (i : Fin 2) (J : Finset (Fin (ng g)))
        (hJ : (descriptor (A.model g (ng g) X) (hc g (ng g) X) (chosenSourceLift (A.model g (ng g) X).surface) (β g X) σ.val).PlanarSide i J)
        (hsJ : capScore P g (ng g) J.card ((A.model g (ng g) X).curves.length (σ.val.val i)) ∈ scores)
        (hmJ : capMark g (ng g) J.card ∈ marks) :
        (A.model g (ng g) X).curves.length (σ.val.val i) ≤ δ := by
      have hmark : capScoreRadius P g (ng g) J.card W =
          W * capMark g (ng g) J.card / (denseEpsilon g (ng g) * denseS P g (ng g)) := by
        unfold capScoreRadius capMark
        field_simp [he.ne',hS.ne']
      refine (hBound X σ.val i J hJ hsJ).trans ?_
      rw [hmark]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmsup hmJ) hW)
        (mul_pos he hS).le).trans hWindow.le
    let τ : Window (A.model g (ng g) X) 2 δ := ⟨σ.val.val,σ.val.property.1,σ.val.property.2.1,
      σ.val.property.2.2.1,fun i => by
        fin_cases i
        · exact hLength 0 U hU hsU hmU
        · exact hLength 1 V hV hsV hmV⟩
    exact ⟨⟨τ,⟨U,V,hU,hV,hstrict,hsU,hsV,hmU,hmV⟩⟩,hv⟩

end WP.V5.Stage1.NestedPlanarOrbits
