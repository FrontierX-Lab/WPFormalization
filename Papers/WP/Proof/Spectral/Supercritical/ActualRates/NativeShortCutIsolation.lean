import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeShortCutTree
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeNestedPairCount
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Source

/-! The low-score root leaves of L.2 on the original complete short cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
open Set Filter MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators Topology
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.Stage1.NestedPlanar WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.Stage1.NestedPlanarRecognition WP.V5.Stage1.RootedClasses
open WP.V5.SourceCuspLabels
open WP.V5.Stage1.RootLeafIsolation WP.V5.DenseGeometry WP.V5.Stage1.LogCuspBudget WP.V5.RawFibre

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
  (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n X
local notation "l" => chosenAmbientWPLift W₀ g n X
local instance : DiscreteTopology (l).group := source_lift_discrete (B).surface l
local instance : IsCancelSMul (l).group ℍ := source_lift_free (B).surface l

private def shortSubwindow {s : ℕ} {δ : ℝ} (σ : Window B r δ) (j : Fin s ↪ Fin r) : Window B s δ :=
  ⟨σ.val ∘ j,σ.property.1.comp j.injective,fun i => σ.property.2.1 (j i),
    fun i k hik => σ.property.2.2.1 (j i) (j k) (j.injective.ne hik),
    fun i => σ.property.2.2.2 (j i)⟩

/-- Two selected edges of the complete physical cut retain their actual
    planar cusp sides even when every other short waist is glued back. -/
private theorem short_subwindow_planar_side_iff {s : ℕ} {δ : ℝ}
    (σ : Window B r δ) (j : Fin s ↪ Fin r) (i : Fin s) (U : Finset (Fin n)) :
    (descriptor B (hc g n X) l (β X) σ).PlanarSide (j i) U ↔
      (descriptor B (hc g n X) l (β X) (shortSubwindow A X σ j)).PlanarSide i U := by
  let κ := nativeTuple B (hc g n X) l σ
  let κ' := nativeTuple B (hc g n X) l (shortSubwindow A X σ j)
  let hf := source_lift_finite_area (B).surface (hc g n X) l
  have h := MarkedCut.native_singleton_planar_side_iff (l).group κ
    (nativeTuple_injective B (hc g n X) l σ)
    (nativeTuple_simple B (hc g n X) l σ)
    (nativeTuple_disjoint B (hc g n X) l σ) hf (β X) (j i) U
  have h' := MarkedCut.native_singleton_planar_side_iff (l).group κ'
    (nativeTuple_injective B (hc g n X) l (shortSubwindow A X σ j))
    (nativeTuple_simple B (hc g n X) l (shortSubwindow A X σ j))
    (nativeTuple_disjoint B (hc g n X) l (shortSubwindow A X σ j)) hf (β X) i U
  exact h.trans h'.symm

private theorem native_nested_short_pair_one_le (hg : 17 ≤ g) (R δ : ℝ)
    (hQ : 0 < primitivePlanarEffectiveScale g n) (σ : Window B 2 δ)
    (U V : Finset (Fin n))
    (hU : (descriptor B (hc g n X) l (β X) σ).PlanarSide 0 U)
    (hV : (descriptor B (hc g n X) l (β X) σ).PlanarSide 1 V) (hsub : V ⊂ U)
    (hScore : Real.sqrt (primitivePlanarEffectiveScale g n) * (B).curves.length (σ.val 1) /
          ((V.card : ℝ)-1) ≤ R ∨
      Real.sqrt (primitivePlanarEffectiveScale g n) * (B).curves.length (σ.val 0) /
          ((U.card : ℝ)-1) ≤ R) :
    1 ≤ nativePathPairStatisticAtLift A hc T (chosenAmbientWPLift W₀ _ _) β δ (nativeIsolationPairTest g n R δ) X := by
  let Q := primitivePlanarEffectiveScale g n
  obtain ⟨a,b,p,ha,hb,hab,hp,hIso,hVcard,hUcard⟩ :=
    original_native_nested_path_of_cut A hc T β hg X σ U V hU hV hsub
  let j : Fin n := ⟨a-1,by omega⟩
  let k : Fin n := ⟨b-2,by omega⟩
  have hj : j.val+1 = a := by dsimp [j]; omega
  have hk : k.val+2 = b := by dsimp [k]; omega
  let ℓ (i : Fin 2) := (B).curves.length (σ.val i)
  have hPos (i : Fin 2) : 0 ≤ ℓ i := by
    change 0 ≤ (B).curves.length (σ.val i)
    rw [← primitiveEquiv_length (B).surface (hc g n X) (B).curves l]
    exact (Classes.length_pos (l).group (nativeTuple B (hc g n X) l σ i)).le
  have hLen (i : Fin 2) : ℓ i ≤ δ := σ.property.2.2.2 i
  have hOuter : (a : ℝ)+(b : ℝ) = (U.card : ℝ) := by exact_mod_cast hUcard
  have hUge : 2 ≤ U.card := by omega
  have hVge : 2 ≤ V.card := by omega
  have hTest : 1 ≤ nativeIsolationPairTest g n R δ a b ℓ := by
    unfold nativeIsolationPairTest
    rcases hScore with hS | hS
    · have hB := physical_score_length_bound Q R (ℓ 1) V.card hQ hVge hS
      have hI : ∀ i, ℓ i ∈ innerWindows Q R δ b i := by
        intro i
        fin_cases i
        · exact ⟨hPos 0,hLen 0⟩
        · change ℓ 1 ∈ Icc 0 (min δ (R*((b:ℝ)-1)/Real.sqrt Q))
          exact ⟨hPos 1,le_min (hLen 1) (by simpa only [hVcard] using hB)⟩
      exact le_add_right (show pantsWindowTest (innerWindows Q R δ b) ℓ = 1 from ite_eq_left hI).ge
    · have hB := physical_score_length_bound Q R (ℓ 0) U.card hQ hUge hS
      have hO : ∀ i, ℓ i ∈ outerWindows Q R δ a b i := by
        intro i
        fin_cases i
        · change ℓ 0 ∈ Icc 0 (min δ (R*((a:ℝ)+(b:ℝ)-1)/Real.sqrt Q))
          exact ⟨hPos 0,le_min (hLen 0) (by simpa only [hOuter] using hB)⟩
        · exact ⟨hPos 1,hLen 1⟩
      exact le_add_left (show pantsWindowTest (outerWindows Q R δ a b) ℓ = 1 from ite_eq_left hO).ge
  unfold nativePathPairStatisticAtLift
  refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin n => ∑ k : Fin n, _) (fun _ _ => zero_le)
    (Finset.mem_univ j))
  refine le_trans ?_ (Finset.single_le_sum (f := fun k : Fin n => if j.val+1+(k.val+2) ≤ n then _ else 0)
    (fun _ _ => zero_le) (Finset.mem_univ k))
  rw [hj,hk,ite_eq_left hab]
  let p' : ↥(rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
    (g:=g) (n:=n) (cuspNumbers n a b)) := ⟨p,hp⟩
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p'))
  unfold trueShapeLengthSumAtLift
  refine le_trans ?_ (ENNReal.le_tsum σ)
  change Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut p'.val.val)) at hIso
  rw [ite_eq_left hIso]
  exact hTest

private theorem connected_cut_pair {m k : ℕ} {D : MulticurveCutData m k}
    {a b : Fin D.components}
    (hab : D.AdjacentWithin {a,b} a b) (hba : D.AdjacentWithin {a,b} b a) :
    D.ConnectedWithin {a,b} := by
  refine ⟨⟨a,by simp⟩,?_⟩
  intro i hi j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact .refl
  · exact .single hab
  · exact .single hba
  · exact .refl

private theorem connected_cut_singleton {m k : ℕ} {D : MulticurveCutData m k} (a : Fin D.components) :
    D.ConnectedWithin {a} := by
  refine ⟨⟨a,by simp⟩,?_⟩
  intro i hi j hj
  rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hj]

private theorem nested_planar_path_sides (h : Fin 3 → ℕ) (c : Fin n → Fin 3)
    (h₁ : h 1 = 0) (h₂ : h 2 = 0) :
    let D := pathSkeleton.cutData h c
    D.IsSide 0 ({1,2} : Finset (Fin 3)) ∧ D.SideGenus ({1,2} : Finset (Fin 3)) 0 ∧
      D.IsSide 1 ({2} : Finset (Fin 3)) ∧ D.SideGenus ({2} : Finset (Fin 3)) 0 := by
  intro D
  have hmem₀ : (0 : Fin 3) ∈ ({0,1} : Finset (Fin 3)) := by decide
  have hmem₁ : (1 : Fin 3) ∈ ({0,1} : Finset (Fin 3)) := by decide
  have hmem₁' : (1 : Fin 3) ∈ ({1,2} : Finset (Fin 3)) := by decide
  have hmem₂ : (2 : Fin 3) ∈ ({1,2} : Finset (Fin 3)) := by decide
  have h01 : D.AdjacentWithin ({0,1} : Finset (Fin 3)) (0 : Fin 3) (1 : Fin 3) :=
    ⟨hmem₀,hmem₁,0,Or.inl ⟨rfl,rfl⟩⟩
  have h10 : D.AdjacentWithin ({0,1} : Finset (Fin 3)) (1 : Fin 3) (0 : Fin 3) :=
    ⟨hmem₁,hmem₀,0,Or.inr ⟨rfl,rfl⟩⟩
  have h12 : D.AdjacentWithin ({1,2} : Finset (Fin 3)) (1 : Fin 3) (2 : Fin 3) :=
    ⟨hmem₁',hmem₂,1,Or.inl ⟨rfl,rfl⟩⟩
  have h21 : D.AdjacentWithin ({1,2} : Finset (Fin 3)) (2 : Fin 3) (1 : Fin 3) :=
    ⟨hmem₂,hmem₁',1,Or.inr ⟨rfl,rfl⟩⟩
  have hc₀ := connected_cut_singleton (D:=D) (0 : Fin 3)
  have hc₂ := connected_cut_singleton (D:=D) (2 : Fin 3)
  have hc₀₁ := connected_cut_pair h01 h10
  have hc₁₂ := connected_cut_pair h12 h21
  have hCompl₀ : (Finset.univ : Finset (Fin 3)) \ ({1,2} : Finset (Fin 3)) = {0} := by
    ext i
    fin_cases i <;> decide
  have hCompl₁ : (Finset.univ : Finset (Fin 3)) \ ({2} : Finset (Fin 3)) = ({0,1} : Finset (Fin 3)) := by
    ext i
    fin_cases i <;> decide
  have hcross₀ : D.crossingEdges ({1,2} : Finset (Fin 3)) = {0} := by
    ext i
    simp only [MulticurveCutData.crossingEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    fin_cases i <;> simp [D,CutSkeleton.cutData,pathSkeleton,Xor,Fin.ext_iff]
  have hcross₁ : D.crossingEdges ({2} : Finset (Fin 3)) = {1} := by
    ext i
    simp only [MulticurveCutData.crossingEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    fin_cases i <;> simp [D,CutSkeleton.cutData,pathSkeleton,Xor,Fin.ext_iff]
  have hEdges₀ : D.internalEdges ({1,2} : Finset (Fin 3)) = {1} := by
    ext i
    simp only [MulticurveCutData.internalEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    fin_cases i <;> simp [D,CutSkeleton.cutData,pathSkeleton,Fin.ext_iff]
  have hEdges₁ : D.internalEdges ({2} : Finset (Fin 3)) = ∅ := by
    ext i
    simp only [MulticurveCutData.internalEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    fin_cases i <;> simp [D,CutSkeleton.cutData,pathSkeleton,Fin.ext_iff]
  have hOuter : D.IsSide 0 ({1,2} : Finset (Fin 3)) := by
    refine ⟨hc₁₂.1,?_,hcross₀,hc₁₂,?_⟩
    · rw [hCompl₀]
      exact hc₀.1
    · rw [hCompl₀]
      exact hc₀
  have hInner : D.IsSide 1 ({2} : Finset (Fin 3)) := by
    refine ⟨hc₂.1,?_,hcross₁,hc₂,?_⟩
    · rw [hCompl₁]
      exact hc₀₁.1
    · rw [hCompl₁]
      exact hc₀₁
  refine ⟨hOuter,?_,hInner,?_⟩
  · unfold MulticurveCutData.SideGenus
    rw [hEdges₀]
    change (∑ v ∈ ({1,2} : Finset (Fin 3)), h v) + ({1} : Finset (Fin 2)).card + 1 =
      ({1,2} : Finset (Fin 3)).card + 0
    have hne : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    simp [Finset.sum_insert hne,Finset.card_insert_of_notMem hne,h₁,h₂]
  · unfold MulticurveCutData.SideGenus
    rw [hEdges₁]
    change (∑ v ∈ ({2} : Finset (Fin 3)), h v) + (∅ : Finset (Fin 2)).card + 1 =
      ({2} : Finset (Fin 3)).card + 0
    simp [h₂]

include T in
private theorem original_nested_cut_of_rooted_class {δ : ℝ} (σ : Window B 2 δ)
    {a b : ℕ} (ha : 1 ≤ a)
    (p : ↥(rootedClassSet T pathSkeleton planarVertices (fun _ => 0)
      (g:=g) (n:=n) (cuspNumbers n a b)))
    (hIso : (descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut p.val.val)) :
    ∃ U V : Finset (Fin n),
      (descriptor B (hc g n X) l (β X) σ).PlanarSide 0 U ∧
      (descriptor B (hc g n X) l (β X) σ).PlanarSide 1 V ∧
      V ⊂ U ∧ V.card = b ∧ U.card = a+b := by
  let R := selectedRealization T pathSkeleton planarVertices (fun _ => 0) p.val
  let D := pathSkeleton.cutData R.genus R.cusps
  let I : (descriptor B (hc g n X) l (β X) σ).Isomorphism D := hIso.trans R.isomorphism
  have hr := selectedRealization_roots T pathSkeleton planarVertices (fun _ => 0) p.val
  have h₁ : R.genus 1 = 0 := hr 1 (by simp [planarVertices])
  have h₂ : R.genus 2 = 0 := hr 2 (by simp [planarVertices])
  let R' : pathSkeleton.Realization D := ⟨Equiv.refl _,fun _ => false,by intros; rfl⟩
  have hHist := (Finset.mem_filter.mp p.property).2
  have hA : cutCuspHistogram R'.cusps 1 = a := by
    change cutCuspHistogram R.cusps 1 = a
    simpa [cuspNumbers,selectedCusps,R] using hHist 1 (by simp [planarVertices])
  have hB : cutCuspHistogram R'.cusps 2 = b := by
    change cutCuspHistogram R.cusps 2 = b
    simpa [cuspNumbers,selectedCusps,R] using hHist 2 (by simp [planarVertices])
  let U := D.cuspSet ({1,2} : Finset (Fin 3))
  let V := D.cuspSet ({2} : Finset (Fin 3))
  obtain ⟨hU,gU,hV,gV⟩ := nested_planar_path_sides R.genus R.cusps h₁ h₂
  have hVcard : V.card = b :=
    (cusp_count_at_vertex D (Equiv.refl _) R' rfl 2).symm.trans hB
  have hUcard : U.card = a+b := by
    have hCard := outer_cusp_count D (Equiv.refl _) R' rfl
    change U.card = _ at hCard
    simpa only [hA,hB] using hCard
  have hsub : V ⊂ U := by
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨cusp_subset_of_vertex_subset D (by simp),?_⟩
    intro h
    have hh := congrArg Finset.card h
    change V.card = U.card at hh
    omega
  exact ⟨U,V,(I.planarSide 0 U).mpr ⟨_,hU,gU,rfl⟩,
    (I.planarSide 1 V).mpr ⟨_,hV,gV,rfl⟩,hsub,hVcard,hUcard⟩

private theorem physical_score_le_of_length (Q R ℓ : ℝ) (k : ℕ)
    (hQ : 0 < Q) (hk : 2 ≤ k) (hlen : ℓ ≤ R * ((k : ℝ)-1)/Real.sqrt Q) :
    Real.sqrt Q * ℓ / ((k : ℝ)-1) ≤ R := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  apply (div_le_iff₀ (sub_pos.mpr hk')).mpr
  rw [mul_comm (Real.sqrt Q) ℓ]
  exact (le_div_iff₀ (Real.sqrt_pos.2 hQ)).mp hlen

/-- The original nested pair of distinct short lengths, with at least one
scored waist in the retained window and with the true labelled planar sides. -/
def OriginalShortNestedPair (R δ : ℝ) : Prop :=
  let Q := primitivePlanarEffectiveScale g n
  ∃ (σ : Window B 2 δ) (U V : Finset (Fin n)),
    (descriptor B (hc g n X) l (β X) σ).PlanarSide 0 U ∧
    (descriptor B (hc g n X) l (β X) σ).PlanarSide 1 V ∧ V ⊂ U ∧
    (Real.sqrt Q * (B).curves.length (σ.val 1) / ((V.card : ℝ)-1) ≤ R ∨
      Real.sqrt Q * (B).curves.length (σ.val 0) / ((U.card : ℝ)-1) ≤ R)

/-- The support of the two-rectangle count is exactly the geometric union
event, including overlaps when both of the same physical waists are scored. -/
theorem one_le_native_short_nested_pair_statistic_iff (hg : 17 ≤ g)
    (hQ : 0 < primitivePlanarEffectiveScale g n) (R δ : ℝ) :
    1 ≤ nativePathPairStatisticAtLift A hc T (chosenAmbientWPLift W₀ _ _) β δ (nativeIsolationPairTest g n R δ) X ↔
      OriginalShortNestedPair A hc W₀ β X R δ := by
  constructor
  · intro hN
    by_contra hNone
    have hz : nativePathPairStatisticAtLift A hc T (chosenAmbientWPLift W₀ _ _) β δ (nativeIsolationPairTest g n R δ) X = 0 := by
      unfold nativePathPairStatisticAtLift
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro k _
      split_ifs with hRange
      · apply Finset.sum_eq_zero
        intro p _
        unfold trueShapeLengthSumAtLift
        apply ENNReal.tsum_eq_zero.mpr
        intro σ
        split_ifs with hIso
        · let a := j.val+1
          let b := k.val+2
          obtain ⟨U,V,hU,hV,hsub,hVcard,hUcard⟩ := original_nested_cut_of_rooted_class A hc T W₀ β X
            σ (show 1 ≤ a by dsimp [a]; omega) p hIso.some
          let ℓ (i : Fin 2) := (B).curves.length (σ.val i)
          let Q := primitivePlanarEffectiveScale g n
          have hb : 2 ≤ b := by dsimp [b]; omega
          have hab : 2 ≤ a+b := by omega
          have hOuter : (U.card : ℝ) = (a : ℝ)+(b : ℝ) := by exact_mod_cast hUcard
          by_cases hI : ∀ i, ℓ i ∈ innerWindows Q R δ b i
          · have h := (hI 1).2
            change ℓ 1 ≤ min δ (R*((b:ℝ)-1)/Real.sqrt Q) at h
            have hs := physical_score_le_of_length Q R (ℓ 1) b hQ hb ((le_min_iff.mp h).2)
            exact (hNone ⟨σ,U,V,hU,hV,hsub,Or.inl (by simpa only [hVcard] using hs)⟩).elim
          by_cases hO : ∀ i, ℓ i ∈ outerWindows Q R δ a b i
          · have h := (hO 0).2
            change ℓ 0 ≤ min δ (R*((a:ℝ)+(b:ℝ)-1)/Real.sqrt Q) at h
            have hs := physical_score_le_of_length Q R (ℓ 0) (a+b) hQ hab (by simpa only [Nat.cast_add]
              using (le_min_iff.mp h).2)
            exact (hNone ⟨σ,U,V,hU,hV,hsub,Or.inr (by
              simpa only [hOuter,Nat.cast_add] using hs)⟩).elim
          change pantsWindowTest (innerWindows Q R δ b) ℓ + pantsWindowTest (outerWindows Q R δ a b) ℓ = 0
          simp [pantsWindowTest,hI,hO]
        · rfl
      · rfl
    rw [hz] at hN
    exact (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞) < 1)) hN
  · rintro ⟨σ,U,V,hU,hV,hsub,hScore⟩
    exact native_nested_short_pair_one_le A hc T W₀ β X hg R δ hQ σ U V hU hV hsub hScore

/-- Outside the actual two-path event, every low-score edge in the very
    same complete original cut is a root leaf. -/
theorem native_short_cut_low_score_root_leaf {δ : ℝ}
    (hg : 17 ≤ g) (R : ℝ) (hQ : 0 < primitivePlanarEffectiveScale g n)
    (σ : Window B r δ)
    (hN : nativePathPairStatisticAtLift A hc T (chosenAmbientWPLift W₀ _ _) β δ (nativeIsolationPairTest g n R δ) X < 1) :
    let D := descriptor B (hc g n X) l (β X) σ
    ∀ (root : Fin D.components) (side : Fin r → Finset (Fin D.components)),
      (∀ i, D.IsSide i (side i)) → (∀ i, D.SideGenus (side i) 0) → (∀ i, root ∉ side i) →
      ∀ i, Real.sqrt (primitivePlanarEffectiveScale g n) * (B).curves.length (σ.val i) /
        (((D.cuspSet (side i)).card : ℝ)-1) ≤ R →
      side i = {PlanarCut.childEnd D side i} ∧
        PlanarCut.parentEnd D side i = root ∧ D.internalEdges (side i) = ∅ := by
  intro D root side hSide hGen hRoot i hScore
  have hStable (c : Fin D.components) : WP.Stable (D.genus c) (D.boundaryCount c) :=
    WP.V5.Stage1.OriginalMarkedCut.cut_stable B (hc g n X) l (nativeTuple B (hc g n X) l σ)
      (nativeTuple_injective B (hc g n X) l σ) (nativeTuple_simple B (hc g n X) l σ)
      (nativeTuple_disjoint B (hc g n X) l σ) (β X) c
  apply isolated_root_leaf_of_no_nested_cusp_side D
    (descriptor_connected B (hc g n X) l (β X) σ) side hSide hGen hStable root hRoot i
  have hNest (a b : Fin r) (hab : a ≠ b)
      (hIncl : D.cuspSet (side b) ⊂ D.cuspSet (side a))
      (hLow : Real.sqrt (primitivePlanarEffectiveScale g n) * (B).curves.length (σ.val b) /
          (((D.cuspSet (side b)).card : ℝ)-1) ≤ R ∨
        Real.sqrt (primitivePlanarEffectiveScale g n) * (B).curves.length (σ.val a) /
          (((D.cuspSet (side a)).card : ℝ)-1) ≤ R) : False := by
    let j : Fin 2 ↪ Fin r := ⟨![a,b],by
      intro s t h
      fin_cases s <;> fin_cases t <;> simp_all⟩
    let σ' := shortSubwindow A X σ j
    have hPlan (s : Fin 2) :
        (descriptor B (hc g n X) l (β X) σ').PlanarSide s (D.cuspSet (side (j s))) :=
      (short_subwindow_planar_side_iff A hc W₀ β X σ j s _).mp ⟨_,hSide _,hGen _,rfl⟩
    exact (not_le_of_gt hN) (native_nested_short_pair_one_le A hc T W₀ β X hg R δ hQ σ'
      (D.cuspSet (side a)) (D.cuspSet (side b)) (hPlan 0) (hPlan 1) hIncl hLow)
  intro f hfi h
  rcases h with h | h
  · exact hNest i f hfi.symm h (Or.inr hScore)
  · exact hNest f i hfi h (Or.inl hScore)


variable (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

include Slices MI in
/-- On the original complete WP surface, the two score rectangles have
the rooted path expectation with the original physical boundary lengths. -/
theorem original_native_nested_short_wp_mean
    (hg : 3 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (R δ : ℝ) (hR : 0 ≤ R) (hd : 0 ≤ δ) :
    let N := nativePathPairStatisticAtLift A hc T (chosenAmbientWPLift W₀ _ _) β δ (nativeIsolationPairTest g n R δ)
    Measurable N ∧
      (∫⁻ Y, N Y ∂wpProbability G g n) ≤
        ENNReal.ofReal (Real.exp (2*δ)*nestedZeroBoundaryRectangleSum P g n R δ) := by
  intro N
  obtain ⟨hm,hEq⟩ := native_isolation_pair_statistic_lintegral_eq A hc T β W₀ Slices MI
    hg hn hLabels R δ
  refine ⟨hm,?_⟩
  change (∫⁻ Y, N Y ∂wpProbability G g n) = _ at hEq
  rw [hEq]
  exact actual_all_nested_path_mean_upper T MI hg (by omega) R δ hR hd

include Slices MI in
/-- Uniform original WP first-moment and event bounds for the two scored
waists. Every cusp allocation, including an unpunctured exterior, is kept. -/
theorem original_native_nested_short_wp_uniform_bound (M : ℝ) (hM : 0 < M) :
    ∃ Nmin C : ℝ, 0 < Nmin ∧ 0 < C ∧
      ∀ (g n : ℕ)
        (b : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃
          ParabolicCuspClass (chosenAmbientWPLift W₀ g n Y).group)
        (hg : 17 ≤ g) (hn : 2 ≤ n), (n : ℝ) ≤ M * g →
        Nmin ≤ min (2 * (g : ℝ) - 1) ((n-1 : ℕ) : ℝ) →
        0 < primitivePlanarEffectiveScale g n →
        ∀ (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) b
            (show WP.Stable g n by unfold WP.Stable; omega))
          (R δ : ℝ), 0 ≤ R → 0 ≤ δ → δ ≤ 1 →
          let N := nativePathPairStatisticAtLift A hc T (chosenAmbientWPLift W₀ _ _) b δ (nativeIsolationPairTest g n R δ)
          let bound := C * (primitivePlanarEffectiveScale g n / (n : ℝ)) * R^2 * δ^2
          Measurable N ∧
            MeasurableSet {Y | OriginalShortNestedPair A hc W₀ b Y R δ} ∧
            wpProbability G g n {Y | OriginalShortNestedPair A hc W₀ b Y R δ} ≤
              (∫⁻ Y, N Y ∂wpProbability G g n) ∧
            (∫⁻ Y, N Y ∂wpProbability G g n) ≤ ENNReal.ofReal bound := by
  obtain ⟨Nmin,C,hMin,hC,hbound⟩ := actual_nested_rectangle_prefactor_bound P M hM
  refine ⟨Nmin,Real.exp 2 * C,hMin,by positivity,?_⟩
  intro g n b hg hn hDen hMin' hQ hLabels R δ hR hd hδ N bound
  obtain ⟨hm,hMean⟩ := original_native_nested_short_wp_mean A hc T W₀ b Slices MI
    (by omega) hn hLabels R δ hR hd
  have hEvent : {Y | OriginalShortNestedPair A hc W₀ b Y R δ} = {Y | 1 ≤ N Y} := by
    ext Y
    exact (one_le_native_short_nested_pair_statistic_iff A hc T W₀ b Y hg hQ R δ).symm
  refine ⟨hm,?_,?_,hMean.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [hEvent]
    exact measurableSet_le measurable_const hm
  · rw [hEvent]
    simpa only [div_one] using
      (meas_ge_le_lintegral_div (μ:=wpProbability G g n) hm.aemeasurable
        (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤))
  · have hn' : 1 ≤ n := by omega
    have hNum := hbound g n (by omega) hn' hDen hMin' hQ R δ hR hd
    have hExp : Real.exp (2 * δ) ≤ Real.exp 2 := by
      exact Real.exp_le_exp.mpr (by linarith)
    change _ ≤ Real.exp 2 * C * (primitivePlanarEffectiveScale g n / (n : ℝ)) * R^2 * δ^2
    calc
      _ ≤ Real.exp 2 * (C * (primitivePlanarEffectiveScale g n / (n : ℝ)) * R^2 * δ^2) :=
        mul_le_mul hExp hNum (nested_zero_boundary_rectangle_sum_nonneg P g n hn' R δ hR hd)
          (Real.exp_pos _).le
      _ = _ := by ring

/-- Literal low-score isolation property for the same actual native
    cut as the tree and physical area estimates. -/
def OriginalShortCutLeafIsolation {g n : ℕ} (st : WP.Stable g n)
    (Y : G.Moduli g n (fun _ => 0)) (R δ : ℝ) : Prop :=
  ∀ (r : ℕ) (σ : Window (A.model g n Y) r δ),
    let D := descriptor (A.model g n Y) (hc g n Y)
      (chosenAmbientWPLift W₀ g n Y) (sourceCuspEquivAtWPLift W₀ g n st Y) σ
    ∀ (root : Fin D.components) (side : Fin r → Finset (Fin D.components)),
      (∀ i,D.IsSide i (side i)) → (∀ i,D.SideGenus (side i) 0) → (∀ i,root ∉ side i) →
      ∀ i, Real.sqrt (primitivePlanarEffectiveScale g n) * (A.model g n Y).curves.length (σ.val i) /
        (((D.cuspSet (side i)).card : ℝ)-1) ≤ R →
      side i = {PlanarCut.childEnd D side i} ∧
        PlanarCut.parentEnd D side i = root ∧ D.internalEdges (side i) = ∅

include Slices MI in
/-- The actual low-score edges of the original complete short cut are
    isolated root leaves off one measurable negligible WP event. The
    source cusp labels and both original physical periods are kept. -/
theorem original_native_short_cut_isolation_high_probability
    (ns : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (ns g : ℝ) / Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDen : ∀ᶠ j in atTop,(ns j : ℝ) ≤ M*j)
    (R δ : ℕ → ℝ) (hR : ∀ᶠ j in atTop,0 ≤ R j) (hd : ∀ᶠ j in atTop,0 ≤ δ j)
    (hdlim : Tendsto δ atTop (𝓝 0)) (hprod : Tendsto (fun j => R j*δ j) atTop (𝓝 0)) :
    ∃ E : (j : ℕ) → Set (G.Moduli j (ns j) (fun _ => 0)),
      (∀ j,MeasurableSet (E j)) ∧
      Tendsto (fun j => wpProbability G j (ns j) (E j)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop,∀ (st : WP.Stable j (ns j)) (Y : G.Moduli j (ns j) (fun _ => 0)),Y ∉ E j →
        OriginalShortCutLeafIsolation A hc W₀ st Y (R j) (δ j) := by
  let N (j : ℕ) (st : WP.Stable j (ns j)) :=
    nativePathPairStatisticAtLift A hc T (chosenAmbientWPLift W₀ _ _) (sourceCuspEquivAtWPLift W₀ j (ns j) st) (δ j)
      (nativeIsolationPairTest j (ns j) (R j) (δ j))
  let E (j : ℕ) : Set (G.Moduli j (ns j) (fun _ => 0)) :=
    if h : 3 ≤ j ∧ 2 ≤ ns j then {Y | 1 ≤ N j (by unfold WP.Stable; omega) Y} else ∅
  have hCut (j : ℕ) (hj : 3 ≤ j) (hn : 2 ≤ ns j) (st : WP.Stable j (ns j)) :
      Measurable (N j st) ∧
        (∫⁻ Y,N j st Y ∂wpProbability G j (ns j)) =
          ∫⁻ Y,allNestedPathStatistic T (R j) (δ j) Y ∂wpProbability G j (ns j) :=
    native_isolation_pair_statistic_lintegral_eq A hc T (sourceCuspEquivAtWPLift W₀ j (ns j) st)
      W₀ Slices MI hj hn (sourceCuspEquiv_labels W₀ j (ns j) st) (R j) (δ j)
  have hProb (j : ℕ) (hj : 3 ≤ j) (hn : 2 ≤ ns j) (hR : 0 ≤ R j) (hd : 0 ≤ δ j) :
      wpProbability G j (ns j) (E j) ≤
        ENNReal.ofReal (Real.exp (2*δ j)*nestedZeroBoundaryRectangleSum P j (ns j) (R j) (δ j)) := by
    let st : WP.Stable j (ns j) := by unfold WP.Stable; omega
    have hMarkov := meas_ge_le_lintegral_div (μ:=wpProbability G j (ns j))
      (hCut j hj hn st).1.aemeasurable (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    have hP : wpProbability G j (ns j) (E j) ≤ ∫⁻ Y,N j st Y ∂wpProbability G j (ns j) := by
      have hGood : 3 ≤ j ∧ 2 ≤ ns j := ⟨hj,hn⟩
      simpa only [E,dite_eq_left hGood,div_one] using hMarkov
    apply hP.trans
    exact (original_native_nested_short_wp_mean A hc T W₀ (sourceCuspEquivAtWPLift W₀ j (ns j) st)
      Slices MI hj hn (sourceCuspEquiv_labels W₀ j (ns j) st) (R j) (δ j) hR hd).2
  refine ⟨E,?_,?_,?_⟩
  · intro j
    unfold E
    split_ifs with h
    · exact measurableSet_le measurable_const (hCut j h.1 h.2 _).1
    · exact MeasurableSet.empty
  · have h := nested_rectangle_prefactor_tendsto_zero P M hM ns hn hDen R δ hR hd hdlim hprod
    have hu : Tendsto (fun j => ENNReal.ofReal
        (Real.exp (2*δ j)*nestedZeroBoundaryRectangleSum P j (ns j) (R j) (δ j))) atTop (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall (fun _ => zero_le))
    filter_upwards [eventually_ge_atTop (3 : ℕ),(pants_fast_cusps_tendsto_atTop ns hn).eventually_ge_atTop 2,
      hR,hd] with j hj hnj hRj hdj
    exact hProb j hj hnj hRj hdj
  · have hQ := primitive_planar_scale_tendsto_atTop ns hn
    filter_upwards [eventually_ge_atTop (17 : ℕ),(pants_fast_cusps_tendsto_atTop ns hn).eventually_ge_atTop 2,
      hQ.eventually_gt_atTop 0] with j hj hnj hQj
    intro st Y hY r σ
    have hNj : N j st Y < 1 := by
      apply lt_of_not_ge
      intro h
      have hGood : 3 ≤ j ∧ 2 ≤ ns j := ⟨by omega,hnj⟩
      exact hY (by simpa only [E,dite_eq_left hGood,Set.mem_ofPred_eq] using h)
    exact native_short_cut_low_score_root_leaf A hc T W₀ (sourceCuspEquivAtWPLift W₀ j (ns j) st) Y
      hj (R j) hQj σ hNj

include Slices MI in
/-- The original complete short-cut tree and every isolated low-score
    root leaf are verified on one WP good event, at the literal cutoff
    of (17.4) and at any additional score range with Rδ → 0. -/
theorem original_native_short_cut_tree_and_isolation_high_probability
    (ns : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (ns g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDen : ∀ᶠ j in atTop,(ns j : ℝ) ≤ M*j)
    (R : ℕ → ℝ) (hR : ∀ᶠ j in atTop,0 ≤ R j)
    (hprod : Tendsto (fun j => R j *
      (supercriticalCutoffs (primitivePlanarEffectiveScale j (ns j)) 0).1) atTop (𝓝 0)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C_M ≥ C₀,
      let K j := (supercriticalCutoffs (primitivePlanarEffectiveScale j (ns j)) C_M).2.2.1
      let δ j := (supercriticalCutoffs (primitivePlanarEffectiveScale j (ns j)) 0).1
      ∃ Bad : (j : ℕ) → Set (G.Moduli j (ns j) (fun _ => 0)),
        (∀ j,MeasurableSet (Bad j)) ∧
        Tendsto (fun j => (wpProbability G j (ns j)).real (Bad j)) atTop (𝓝 0) ∧
        ∀ᶠ j in atTop,∀ (st : WP.Stable j (ns j)),∀ Y ∉ Bad j,
          OriginalShortCutTreeGeometry A hc W₀ st Y (K j) (δ j) ∧
          OriginalShortCutLeafIsolation A hc W₀ st Y (R j) (δ j) := by
  obtain ⟨C₀,hC₀,hTree⟩ :=
    original_native_short_cut_tree_high_probability A hc W₀ T MI Slices ns hn M hM hDen
  refine ⟨C₀,hC₀,?_⟩
  intro C_M hCM K δ
  have hQ := primitive_planar_scale_tendsto_atTop ns hn
  have hδ : Tendsto δ atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hQ).congr'
    exact Eventually.of_forall (fun j => by dsimp [δ,supercriticalCutoffs]; rw [neg_div])
  have hd : ∀ᶠ j in atTop,0 ≤ δ j :=
    (hQ.eventually_gt_atTop 0).mono (fun _ h => Real.rpow_nonneg h.le _)
  obtain ⟨Evt,hB,hBL,hBT⟩ := hTree C_M hCM
  obtain ⟨E,hE,hEL,hET⟩ := original_native_short_cut_isolation_high_probability A hc T W₀ Slices MI
    ns hn M hM hDen R δ hR hd hδ hprod
  have hEr : Tendsto (fun j => (wpProbability G j (ns j)).real (E j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hEL
  refine ⟨fun j => Evt j ∪ E j,fun j => (hB j).union (hE j),?_,?_⟩
  · have hLim := hBL.add hEr
    rw [add_zero] at hLim
    exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg))
      (Eventually.of_forall (fun j => by
        let _ := wpProbability_isFinite G j (ns j)
        exact measureReal_union_le _ _)) hLim
  · filter_upwards [hBT,hET] with j hj hk
    intro st Y hY
    exact ⟨hj st Y (fun h => hY (Or.inl h)),hk st Y (fun h => hY (Or.inr h))⟩

end WP.V5.Stage1.SupercriticalActualRates
