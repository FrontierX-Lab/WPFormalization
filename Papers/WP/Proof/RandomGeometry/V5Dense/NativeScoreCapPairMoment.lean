import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapRemainder

/-! The unpartitioned second factorial bound on the actual score-marked
cap catalogue, before any cutoff failures. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups Classical Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.V5.EndpointWaists WP.V5.DenseGeometry
open WP.V5.Local.PositiveCutCount WP.Critical WP.RandomGeometry WP.V5.DenseAllrCutCode

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (X : G.Moduli g n (fun _=>0)) (t a b W : ℝ)

local notation "B" => A.model g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local notation "J" => CapStarAllocation g n 2 (fun _ => a) (fun _ => b)
local notation "C" => NativeScoreCapCandidates A hc T β X t (Ioc a b)
local notation "S" => nativeScoreCapPlanarLabels A hc T β X t (Ioc a b)
local notation "I" j:max => capStarScoreWindow P g n 2 (fun q => Subtype.val ((j) q)) (fun _ => 0) (fun _ => t)
local notation "K" j:max => (fun i => Subtype.val ((j) i) + 2)

local instance : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface

private abbrev ScoreOrbitWindows (j : J) (o : GeneralPlanarOrbit T g n 2 (K j)) :=
  {σ : Window B 2 W //
    Nonempty ((descriptor B (hc g n X) l (β X) σ).Isomorphism (T.cut o.val)) ∧
      ∀ i, (B).curves.length (σ.val i) ∈ (I j) i}

def nativeScorePairWindowSum : ℝ≥0∞ :=
  ∑ j : J, ∑ o : GeneralPlanarOrbit T g n 2 (K j),
    trueShapeLengthSum A hc β (T.cut o.val) W (pantsWindowTest (I j)) X

private theorem native_score_pair_sum_eq_card :
    nativeScorePairWindowSum A hc T β X t a b W =
      (Fintype.card (Σ j : J, Σ o, ScoreOrbitWindows A hc T β X t a b W j o) : ℝ≥0∞) := by
  rw [Fintype.card_sigma, Nat.cast_sum, nativeScorePairWindowSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro o _
  unfold trueShapeLengthSum
  rw [tsum_fintype, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [pantsWindowTest]
  split_ifs <;> simp_all

/-- The genuine two-cut chart counts each distinct ordered pair at least
once, keeping both actual cutoff lengths and their separate score marks. -/
theorem native_score_cap_second_factorial_le (hg : 1 ≤ g) (hW : W < 2*epsilon)
    (hLen : ∀ s : C, (B).curves.length (s.2.2.val.val 0) ≤ W) :
    (((Fintype.card C).descFactorial 2) : ℝ≥0∞) ≤
      nativeScorePairWindowSum A hc T β X t a b W := by
  let R := (Finset.univ : Finset C).offDiag
  let D := Σ j : J, Σ o, ScoreOrbitWindows A hc T β X t a b W j o
  let waist (s : C) := s.2.2.val.val 0
  have hinj : Function.Injective waist :=
    native_score_cap_waist_injective A hc T β hg X t (Ioc a b)
  have hWitness (q : ↥R) : ∃ d : D, d.2.2.val.val = ![waist q.val.1,waist q.val.2] := by
    let u : Fin 2 → C := ![q.val.1,q.val.2]
    have hne : u 0 ≠ u 1 := (Finset.mem_offDiag.mp q.property).2.2
    have hu : Function.Injective u := by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    let σ := nativeScoreCapWindow A hc T β X t (Ioc a b) hg W hW u hu (fun i => hLen (u i))
    obtain ⟨o,hI,_⟩ := exists_unique_catalogue A T hc X (β X) σ
    let j : J := fun i => (u i).1
    have hs (i : Fin 2) : (T.cut o).PlanarSide i (S (u i)) :=
      (hI.some.planarSide i _).mp
        (native_score_cap_pair_planar_sides A hc T β X t (Ioc a b) hg W hW u hu (fun i => hLen (u i)) i)
    have hCard (i : Fin 2) : (S (u i)).card = (j i).val+2 :=
      native_score_cap_planar_labels_card A hc T β X t (Ioc a b) hg (u i)
    let d : GeneralPlanarOrbit T g n 2 (K j) :=
      ⟨o,fun i => ⟨S (u i),hs i,hCard i⟩⟩
    refine ⟨⟨j,d,⟨σ,hI,?_⟩⟩,?_⟩
    · intro i
      let e := primitiveEquiv (B).surface (hc g n X) (B).curves l
      have hpos : 0 < (B).curves.length (σ.val i) := by
        rw [←primitiveEquiv_length (B).surface (hc g n X) (B).curves l]
        exact Classes.length_pos (l).group (e (σ.val i))
      exact ⟨by simpa [capScoreRadius] using hpos,(u i).2.2.val.property.2.2.2 (0 : Fin 1)⟩
    · funext i
      fin_cases i <;> rfl
  choose f hf using hWitness
  have hi : Function.Injective f := by
    intro q q' h
    have hwaist := (hf q).symm.trans ((congrArg (fun d : D => d.2.2.val.val) h).trans (hf q'))
    exact Subtype.ext (Prod.ext (hinj (congrFun hwaist 0)) (hinj (congrFun hwaist 1)))
  have hR : (Fintype.card C).descFactorial 2 = R.card := by
    let z := Fintype.card C
    change z.descFactorial 2 = (Finset.univ : Finset C).offDiag.card
    rw [Finset.offDiag_card, Finset.card_univ]
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    change (z-1)*z = z*z-z
    rw [Nat.mul_comm (z-1), Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [native_score_pair_sum_eq_card A hc T β X t a b W, hR, Nat.cast_le]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T) (Col : CollarGeometry G H T)

include Slices MI Col in
/-- The actual two-cap catalogue has the original rectangle expectation
with its original symmetry, lengths, and normalization. -/
theorem native_score_pair_window_law
    (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (hW : W < 2*Real.arsinh 1) (hSub : ∀ (j : J) i, (I j) i ⊆ Icc 0 W) :
    let Z := fun Y => nativeScorePairWindowSum A hc T β Y t a b W
    Measurable Z ∧
      (∫⁻ Y, Z Y ∂wpProbability G g n) =
        ∫⁻ Y, (Nat.card (CapRectangleTuple H Y W
          (fun _ : Fin 2 => 0) (fun _ => t) (fun _ => a) (fun _ => b)) : ℝ≥0∞)
          ∂wpProbability G g n := by
  intro Z
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := by
    intro h
    have := congrArg Prod.fst h
    change g = 1 at this
    omega
  have h20 : (g,n) ≠ (2,0) := by
    intro h
    have := congrArg Prod.snd h
    change n = 0 at this
    omega
  let F (j : J) := pantsWindowTest (I j)
  have hJ (j : J) (i : Fin 2) : MeasurableSet ((I j) i) := measurableSet_Ioc
  have hF (j : J) : Measurable (F j) := pantsWindowTest_measurable _ (hJ j)
  have hTest (j : J) : (fun x : Fin 2 → ℝ => cutLengthTest 2 W x * F j x) = F j := by
    funext x
    rw [cutLengthTest_eq_pantsWindowTest]
    by_cases hx : ∀ i, x i ∈ (I j) i
    · have hbox (i : Fin 2) : x i ∈ Icc 0 W := hSub j i (hx i)
      simp [F, pantsWindowTest, hx, hbox]
    · simp [F, pantsWindowTest, hx]
  have law := WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W₀ Slices β hs
  let N (j : J) (o : GeneralPlanarOrbit T g n 2 (K j)) :=
    trueShapeLengthSum A hc β (T.cut o.val) W (F j)
  have hLaw (j : J) (o : GeneralPlanarOrbit T g n 2 (K j)) :
      Measurable (N j o) ∧
      (∫⁻ Y, N j o Y ∂wpProbability G g n) =
        ∫⁻ Y, T.orbitSum o.val (F j) Y ∂wpProbability G g n := by
    let p := o.val
    have h := law hLabels h11 h20 2 (T.cut p) (T.cut_stable p)
      (T.cut_connected p) (T.cut_euler p) W (F j) (hF j)
    refine ⟨h.1,?_⟩
    simp only [N, wpProbability,lintegral_smul_measure,smul_eq_mul]
    congr 1
    rw [h.2, MI.orbit_integral p hs h11 h20 (F j) (hF j)]
    congr 1
    have hK := positive_box_kernel_eq 2 W
      (fun x => F j x * ENNReal.ofReal ((T.cut p).volumeProduct G x))
    simp_rw [←mul_assoc] at hK
    simp_rw [congrFun (hTest j)] at hK
    exact hK
  have hMeas (j : J) (o : GeneralPlanarOrbit T g n 2 (K j)) :=
    MI.orbitSum_measurable o.val (F j) (hF j)
  have hZ : Z = fun Y => ∑ j, ∑ o, N j o Y := rfl
  rw [hZ]
  refine ⟨Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun o _ => (hLaw j o).1)),?_⟩
  have hCount (Y : G.Moduli g n (fun _=>0)) :
      (Nat.card (CapRectangleTuple H Y W (fun _ : Fin 2 => 0) (fun _ => t)
        (fun _ => a) (fun _ => b)) : ℝ≥0∞) = ∑ j : J,
        ∑ o : GeneralPlanarOrbit T g n 2 (K j), T.orbitSum o.val (F j) Y := by
    rw [capRectangleTuple_card H (by omega) hn, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [←generalPlanarTupleWindowSum_test_eq_count H Y (K j) W (I j)]
    simpa only [tsum_fintype] using (generalPlanar_weighted_orbit_sum T Col (by omega) Y (K j) W hW
      (F j) (pantsWindowTest_support (I j) W (hSub j))).symm
  simp_rw [hCount]
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun o _ => (hLaw j o).1)),
    lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun o _ => hMeas j o))]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_finsetSum _ (fun o _ => (hLaw j o).1),lintegral_finsetSum _ (fun o _ => hMeas j o)]
  exact Finset.sum_congr rfl (fun o _ => (hLaw j o).2)

end WP.V5.DenseCapCount
