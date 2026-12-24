import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapTuples
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.LengthKernel

/-! Mixed Borel length filters on the same actual native cap tuples. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicThin
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.EndpointWaists WP.RandomGeometry WP.Critical WP.V5.Local.PositiveCutCount
open WP.V5.AnnularMean

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T)

variable (t₀ a₀ b₀ : ℝ)
local notation "WP₀" => G.Moduli g n (fun _ => 0)
local notation "J" => CapStarAllocation g n r (fun _ => a₀) (fun _ => b₀)
local notation "k" j:max => (fun i => (j i).val+2)
local notation "Win" j:max => capStarScoreWindow P g n r (fun i => (j i).val) (fun _ => 0) (fun _ => t₀)

include Slices MI in
/-- The actual filtered tuple statistic is Borel and has its exact
weighted WP orbit moment. Individual filters may depend on the slot
and on the original cusp type. -/
theorem native_filtered_score_tuple_lintegral_eq
    (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (W : ℝ) (hW : W < 2*epsilon)
    (hLen : ∀ Y : WP₀, ∀ s : NativeScoreCapCandidates A hc T β Y t₀ (Ioc a₀ b₀),
      (A.model g n Y).curves.length (s.2.2.val.val 0) ≤ W)
    (test : Fin r → ℕ → Set ℝ) (hTest : ∀ i l, MeasurableSet (test i l))
    (hSub : ∀ (j : J) i, (Win j) i ∩ test i ((j i).val+2) ⊆ Icc 0 W) :
    let count (Y : WP₀) := Fintype.card (NativeFilteredScoreTuples A hc T β Y t₀ a₀ b₀ test)
    let value (Y : WP₀) := ∑ j : J, ∑ o : GeneralPlanarOrbit T g n r (k j),
      T.orbitSum o.val (pantsWindowTest (fun i => (Win j) i ∩ test i ((j i).val+2))) Y
    Measurable count ∧ (∫⁻ Y, (count Y:ℝ≥0∞) ∂wpProbability G g n) =
      ∫⁻ Y, value Y ∂wpProbability G g n := by
  intro count value
  let I (j : J) (i : Fin r) := (Win j) i ∩ test i ((j i).val+2)
  let F (j : J) := pantsWindowTest (I j)
  let Q (j : J) (o : GeneralPlanarOrbit T g n r (k j)) := trueShapeLengthSum A hc β (T.cut o.val) W (F j)
  let O (j : J) (o : GeneralPlanarOrbit T g n r (k j)) := T.orbitSum o.val (F j)
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := fun h => by have hh := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have hh := congrArg Prod.snd h; omega
  have hF (j : J) : Measurable (F j) :=
    pantsWindowTest_measurable (I j) (fun i => measurableSet_Ioc.inter (hTest i ((j i).val+2)))
  have hO (j : J) (o : GeneralPlanarOrbit T g n r (k j)) : Measurable (O j o) :=
    MI.orbitSum_measurable o.val _ (hF j)
  have hLaw (j : J) (o : GeneralPlanarOrbit T g n r (k j)) :
      Measurable (Q j o) ∧ (∫⁻ Y, Q j o Y ∂wpProbability G g n) =
        ∫⁻ Y, O j o Y ∂wpProbability G g n := by
    obtain ⟨hm,hI⟩ := actual_shape_length_weighted_integral A hc T MI W₀ Slices β hs hLabels
      h11 h20 o.val W (F j) (hF j)
    have hf : (fun x : Fin r → ℝ => cutLengthTest r W x * F j x) = F j := by
      funext x
      rw [cutLengthTest_eq_pantsWindowTest]
      by_cases hx : ∀ i, x i ∈ I j i
      · have hBox (i : Fin r) : x i ∈ Icc 0 W := hSub j i (hx i)
        simp [F,pantsWindowTest,hx,hBox]
      · simp [F,pantsWindowTest,hx]
    rw [hf] at hI
    refine ⟨hm,?_⟩
    simp only [wpProbability,lintegral_smul_measure,smul_eq_mul,Q,O]
    rw [hI]
  have hEq : (fun Y => (count Y:ℝ≥0∞)) = fun Y => ∑ j : J, ∑ o, Q j o Y := by
    funext Y
    exact native_filtered_score_tuple_eq_cut_sum A hc T β Y t₀ a₀ b₀ (by omega) W hW (hLen Y) test
  have hMQ (j : J) : Measurable (fun Y => ∑ o, Q j o Y) :=
    Finset.measurable_sum _ (fun o _ => (hLaw j o).1)
  have hMS : Measurable (fun Y => (count Y:ℝ≥0∞)) := by
    rw [hEq]
    exact Finset.measurable_sum _ (fun j _ => hMQ j)
  refine ⟨(MeasurableEmbedding.natCast (α:=ℝ≥0∞)).measurable_comp_iff.mp hMS,?_⟩
  rw [hEq,lintegral_finsetSum _ (fun j _ => hMQ j)]
  change _ = ∫⁻ Y, ∑ j : J, ∑ o, O j o Y ∂wpProbability G g n
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun o _ => hO j o))]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_finsetSum _ (fun o _ => (hLaw j o).1),lintegral_finsetSum _ (fun o _ => hO j o)]
  exact Finset.sum_congr rfl (fun o _ => (hLaw j o).2)

open WP.V5.DenseGeometry

/-- A rectangle in the original marked score coordinates, read in one
slot through its original cusp type and physical waist length. -/
def capRectangleNativeLengthTests (s t a b : Fin r → ℝ) (i : Fin r) (l : ℕ) : Set ℝ :=
  if capMark g n l ∈ Ioc (a i) (b i) then
    Ioc (capScoreRadius P g n l (s i)) (capScoreRadius P g n l (t i))
  else ∅

theorem cap_rectangle_native_length_tests_measurable (s t a b : Fin r → ℝ)
    (i : Fin r) (l : ℕ) : MeasurableSet (capRectangleNativeLengthTests (P:=P) (g:=g) (n:=n) s t a b i l) := by
  unfold capRectangleNativeLengthTests
  split_ifs
  · exact measurableSet_Ioc
  · exact MeasurableSet.empty

variable (s t a b : Fin r → ℝ)
local notation "Tests" => capRectangleNativeLengthTests (P:=P) (g:=g) (n:=n) s t a b
local notation "Js" => CapStarAllocation g n r a b
local notation "Ws" j:max => capStarScoreWindow P g n r (fun i => (j i).val) s t

include Slices MI in
/-- The actual heterogeneous rectangle tuples have the same mixed
factorial moment as the original P.1 count. The identity comes from the
same physical cut and the genuine WP length law, before taking limits. -/
theorem native_score_mixed_rectangle_tuple_moment_eq
    (Col : CollarGeometry G H T) (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (W : ℝ) (hW : W < 2*epsilon) (hW' : W < 2*Real.arsinh 1)
    (hLen : ∀ Y : WP₀, ∀ c : NativeScoreCapCandidates A hc T β Y t₀ (Ioc a₀ b₀),
      (A.model g n Y).curves.length (c.2.2.val.val 0) ≤ W)
    (hMaster : ∀ (j : J) i, (Win j) i ⊆ Icc 0 W)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, t i ≤ t₀)
    (hMarks : ∀ i, Ioc (a i) (b i) ⊆ Ioc a₀ b₀) :
    let count (Y : WP₀) := Fintype.card (NativeFilteredScoreTuples A hc T β Y t₀ a₀ b₀ Tests)
    Measurable count ∧
      (∫⁻ Y, (count Y:ℝ≥0∞) ∂wpProbability G g n) =
        ENNReal.ofReal (∫ Y : WP₀, (Nat.card (CapRectangleTuple H Y W s t a b):ℝ) ∂wpProbability G g n) := by
  intro count
  let I (j : J) (i : Fin r) := (Win j) i ∩ Tests i ((j i).val+2)
  have hL (j : J) (i : Fin r) : I j i ⊆ Icc 0 W := fun _ h => hMaster j i h.1
  obtain ⟨hm,hLaw⟩ := native_filtered_score_tuple_lintegral_eq A hc T β W₀ Slices MI
    t₀ a₀ b₀ hg hn hLabels W hW hLen Tests (cap_rectangle_native_length_tests_measurable s t a b) hL
  refine ⟨hm,?_⟩
  have hMember (m : Set ℝ) (q : ℕ) :
      q ∈ capScoreMarkIndices g n m ↔ q ∈ Finset.range (n-1) ∧ capMark g n (q+2) ∈ m := by
    simp only [capScoreMarkIndices,Finset.mem_filter]
  let good (j : J) := ∀ i, capMark g n ((j i).val+2) ∈ Ioc (a i) (b i)
  let read : Subtype good ≃ Js :=
    { toFun := fun j i => ⟨(j.val i).val,
        (hMember _ _).2 ⟨((hMember _ _).1 (j.val i).property).1,j.property i⟩⟩
      invFun := fun j => ⟨fun i => ⟨(j i).val,(hMember _ _).2
        ⟨((hMember _ _).1 (j i).property).1,hMarks i ((hMember _ _).1 (j i).property).2⟩⟩,
        fun i => ((hMember _ _).1 (j i).property).2⟩
      left_inv := by intro j; apply Subtype.ext; funext i; rfl
      right_inv := by intro j; funext i; rfl }
  have hS₀ := (dense_parameters_positive P g n (by omega) hn).2.2.2.2
  have hV (j : J) (i : Fin r) :
      Ioc (capScoreRadius P g n ((j i).val+2) (s i)) (capScoreRadius P g n ((j i).val+2) (t i)) ⊆
        (Win j) i := by
    have hk : 0 ≤ (((((j i).val+2):ℕ):ℝ)-1) := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) (j i).val]
    change Ioc _ _ ⊆ Ioc (capScoreRadius P g n ((j i).val+2) 0)
      (capScoreRadius P g n ((j i).val+2) t₀)
    apply Ioc_subset_Ioc
    · unfold capScoreRadius
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hs i) hk) hS₀.le
    · unfold capScoreRadius
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (ht i) hk) hS₀.le
  have hGood (j : Subtype good) : I j.val = Ws (read j) := by
    funext i
    change (Win j.val) i ∩ Tests i ((j.val i).val+2) = _
    rw [capRectangleNativeLengthTests,ite_eq_left (j.property i),inter_eq_right.mpr (hV j.val i)]
    rfl
  have hBad (j : J) (h : ¬good j) (x : Fin r → ℝ) : pantsWindowTest (I j) x = 0 := by
    change ¬∀ i, capMark g n ((j i).val+2) ∈ Ioc (a i) (b i) at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hNo : ¬∀ i, x i ∈ I j i := by
      intro hh
      have hmem : x i ∈ Tests i ((j i).val+2) := (hh i).2
      simp only [capRectangleNativeLengthTests,hi,ite_false,mem_empty_iff_false] at hmem
    simp [pantsWindowTest,hNo]
  let V (Y : WP₀) (j : J) := ∑ o : GeneralPlanarOrbit T g n r (k j),
    T.orbitSum o.val (pantsWindowTest (I j)) Y
  let V' (Y : WP₀) (j : Js) := ∑ o : GeneralPlanarOrbit T g n r (k j),
    T.orbitSum o.val (pantsWindowTest (Ws j)) Y
  have hTransfer (Y : WP₀) :
      (∑ j : J,V Y j) = ∑ j : Js,V' Y j := by
    calc
      _ = ∑ j ∈ Finset.univ.filter good, V Y j := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : good j
        · rw [ite_eq_left hj]
        · rw [ite_eq_right hj]
          have hh := hBad j hj
          simp [V,MulticurveTopology.orbitSum,hh]
      _ = ∑ j : Subtype good, V Y j.val :=
        Finset.sum_subtype (Finset.univ.filter good)
          (fun j => by simp only [Finset.mem_filter,Finset.mem_univ,true_and,good]) (V Y)
      _ = ∑ j : Subtype good, V' Y (read j) := by
        apply Finset.sum_congr rfl
        intro j _
        change (∑ o : GeneralPlanarOrbit T g n r (k j.val), T.orbitSum o.val (pantsWindowTest (I j.val)) Y) = _
        rw [hGood j]
        rfl
      _ = _ := read.sum_comp (V' Y)
  have hPhysical (j : Js) (i : Fin r) : (Ws j) i ⊆ Icc 0 W := by
    let u := (read.symm j)
    have he : read u = j := read.apply_symm_apply _
    rw [←he,←hGood u]
    exact hL u.val i
  let old (Y : WP₀) := Nat.card (CapRectangleTuple H Y W s t a b)
  have hOld (Y : WP₀) : (old Y:ℝ≥0∞) = ∑ j : Js, V' Y j := by
    dsimp only [old]
    rw [capRectangleTuple_card H (by omega) hn,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [←generalPlanarTupleWindowSum_test_eq_count H Y (k j) W (Ws j)]
    have h := generalPlanar_weighted_orbit_sum T Col (by omega) Y (k j) W hW' (pantsWindowTest (Ws j))
      (pantsWindowTest_support (Ws j) W (hPhysical j))
    simpa only [tsum_fintype,V'] using h.symm
  let : IsFiniteMeasure (wpProbability G g n) := wpProbability_isFinite G g n
  have hOldInt : Integrable (fun Y => (old Y:ℝ)) (wpProbability G g n) := by
    simp_rw [old,capRectangleTuple_card H (by omega : 1 ≤ g) hn,Nat.cast_sum]
    exact integrable_finsetSum _ (fun j _ => generalPlanarWindowCount_integrable H T Col MI
      (by omega) (k j) W hW' (Ws j) (fun _ => measurableSet_Ioc) (hPhysical j) (wpProbability G g n))
  apply hLaw.trans
  rw [ofReal_integral_eq_lintegral_ofReal hOldInt (ae_of_all _ fun Y => Nat.cast_nonneg (old Y))]
  simp only [ENNReal.ofReal_natCast]
  apply lintegral_congr
  intro Y
  exact (hTransfer Y).trans (hOld Y).symm

end WP.V5.DenseCapCount
