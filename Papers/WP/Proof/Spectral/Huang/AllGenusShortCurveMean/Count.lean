import Papers.WP.Proof.Spectral.Huang.AllGenusShortCurveMean.Inverse

/-! The original CLOSED simple count is measurable also on spheres, from
its complete one-edge primitive/orbit dictionary, without a g>=1 lemma. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
universe u v w z
namespace WP.V5.Spectral.AllGenusShort
open WP WP.External WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Spectral.InverseShort WP.V5.Spectral.ShortCount
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)

theorem simple_curve_count_nn_eq_orbits {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (s : ℝ) :
    ENNReal.ofReal (simpleCurveCount H X s)=
      ∑o : Top.Orbit g n 1,Top.orbitSum o (WP.Critical.cutLengthTest 1 s) X := by
  have he : ENNReal.ofReal (simpleCurveCount H X s)=
      ∑_gamma∈simpleLengthFamily (H:=H) X s,(1 : ℝ≥0∞) := by
    simp [simpleCurveCount]
  rw [he]
  classical
  let A := {gamma : H.Primitive g n X // H.simple gamma}
  let S : Set A := {gamma | H.length gamma.val  ≤  s}
  let e : S ≃ {gamma : H.Primitive g n X // gamma ∈ simpleLengthFamily (H := H) X s} :=
    { toFun := fun gamma => ⟨gamma.val.val,
        (mem_simpleLengthFamily (H := H) X s _).mpr ⟨gamma.property, gamma.val.property⟩⟩
      invFun := fun gamma => ⟨⟨gamma.val,
        ((mem_simpleLengthFamily (H := H) X s _).mp gamma.property).2⟩,
        ((mem_simpleLengthFamily (H := H) X s _).mp gamma.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  calc
    _ = ∑' j : allSimpleIndex Top X,
        WP.Critical.cutLengthTest 1 s (fun _ => H.length (j.2.val 0)) := by
      symm
      rw [ENNReal.tsum_sigma', tsum_fintype]
      apply Finset.sum_congr rfl
      intro o _
      apply tsum_congr
      intro gamma
      congr 1
      funext i
      rw [Fin.eq_zero i]
    _ = ∑' gamma : A, WP.Critical.cutLengthTest 1 s (fun _ => H.length gamma.val) :=
      (allSimpleIndexEquiv Top X).tsum_eq (fun gamma =>
        WP.Critical.cutLengthTest 1 s (fun _ => H.length gamma.val))
    _ = ∑' gamma : A, S.indicator (fun _ => (1 : ℝ≥0∞)) gamma := by
      apply tsum_congr
      intro gamma
      have hmem : (fun _ : Fin 1 => H.length gamma.val) ∈ WP.Critical.cutLengthBox 1 s ↔
          gamma ∈ S := by
        change ((∀ i : Fin 1, 0  ≤  H.length gamma.val) ∧
          (∀ i : Fin 1, H.length gamma.val  ≤  s)) ↔ H.length gamma.val  ≤  s
        simp only [forall_const, (H.length_pos gamma.val).le, true_and]
      by_cases hg : gamma ∈ S
      · simp only [WP.Critical.cutLengthTest, indicator_of_mem (hmem.mpr hg), indicator_of_mem hg]
      · simp only [WP.Critical.cutLengthTest, indicator_of_notMem (fun h => hg (hmem.mp h)),
          indicator_of_notMem hg]
    _ = ∑' gamma : S, (1 : ℝ≥0∞) := (tsum_subtype S (fun _ => (1 : ℝ≥0∞))).symm
    _ = ∑' gamma : {gamma : H.Primitive g n X //
        gamma ∈ simpleLengthFamily (H := H) X s}, (1 : ℝ≥0∞) := e.tsum_eq (fun _ => (1 : ℝ≥0∞))
    _ = _ := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype (simpleLengthFamily (H := H) X s) (fun _ => Iff.rfl)
        (fun _ => (1 : ℝ≥0∞))).symm


include MI in
theorem simple_curve_count_measurable_all_genera {g n : ℕ} (s : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _=>0)=>simpleCurveCount H X s) := by
  have hm : Measurable (fun X : G.Moduli g n (fun _=>0)=>
      ∑o : Top.Orbit g n 1,Top.orbitSum o (WP.Critical.cutLengthTest 1 s) X) :=
    Finset.measurable_sum _ (fun o _=>MI.orbitSum_measurable o _
      (WP.Critical.cutLengthTest_measurable 1 s))
  have he : (fun X : G.Moduli g n (fun _=>0)=>
      (∑o : Top.Orbit g n 1,Top.orbitSum o (WP.Critical.cutLengthTest 1 s) X).toReal)=
      fun X=>simpleCurveCount H X s := by
    funext X
    rw [←simple_curve_count_nn_eq_orbits H Top X s,ENNReal.toReal_ofReal]
    unfold simpleCurveCount
    positivity
  rw [←he]
  exact hm.ennreal_toReal

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

include Top MI A AC B W Slices M N in
/-- One C,N before ALL genera/cusps AND ALL s in [0,1], for the complete
original unoriented simple catalogue. The sphere uses actual measurability. -/
theorem actual_short_simple_count_mean_all_genera (a : ℝ) (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∃N0 : ℕ,3 ≤ N0 ∧
      ∀g n : ℕ,N0 ≤ n → a*(g:ℝ) ≤ (n:ℝ) → ∀s : ℝ,0 ≤ s → s ≤ 1 → 
        Integrable (fun X : G.Moduli g n (fun _=>0)=>simpleCurveCount H X s)
          (wpProbability G g n) ∧
        (∫X : G.Moduli g n (fun _=>0),simpleCurveCount H X s
          ∂wpProbability G g n) ≤ C*(n:ℝ)*s^2 := by
  obtain ⟨C,hC,N0,hN0,hmain⟩ :=
    actual_inverse_short_curve_mean_all_genera Top MI A AC B W Slices M N a ha
  refine ⟨C,hC,N0,hN0,?_⟩
  intro g n hn hden s hs hs1
  obtain ⟨hInv,hbound⟩ := hmain g n hn hden s hs hs1
  have hCount : Integrable (fun X : G.Moduli g n (fun _=>0)=>simpleCurveCount H X s)
      (wpProbability G g n) := by
    apply (hInv.const_mul s).mono'
      (simple_curve_count_measurable_all_genera H Top MI s).aestronglyMeasurable
    exact Eventually.of_forall (fun X=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ simpleCurveCount H X s by
        unfold simpleCurveCount;positivity)]
      exact count_le_length_mul_inverse H X s)
  refine ⟨hCount,?_⟩
  calc
    _ ≤ ∫X : G.Moduli g n (fun _=>0),s*simpleInverseSum (H:=H) X s
        ∂wpProbability G g n := integral_mono hCount (hInv.const_mul s)
      (fun X=>count_le_length_mul_inverse H X s)
    _=s*∫X : G.Moduli g n (fun _=>0),simpleInverseSum (H:=H) X s
        ∂wpProbability G g n := integral_const_mul _ _
    _ ≤ s*(C*(n:ℝ)*s) := mul_le_mul_of_nonneg_left hbound hs
    _=_ := by ring

end WP.V5.Spectral.AllGenusShort
