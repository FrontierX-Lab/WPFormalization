import Papers.WP.Proof.Probability.OriginalRadialWienerMinimum

/-! The tail infimum of the original radial Wiener process conditional
on its actual compact history. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set WithLp MeasureTheory WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev PastTuple (s : ℝ≥0) := Fin 3 → C(Iic s, ℝ)
private abbrev P := radialWienerCoordinatesLaw

private theorem measurable_joint_minimum :
    Measurable (fun p : R3 × RadialWienerCoordinates => shiftedRadialWienerMinimum p.1 p.2) := by
  have hPath : Measurable (fun p : R3 × RadialWienerCoordinates => shiftedRadialWiener p.1 p.2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (measurable_fst.add ((measurable_originalWienerVector t).comp measurable_snd)).norm
  apply measurable_of_Iio
  intro z
  let A : Set C(ℝ≥0, ℝ) := ⋂ t : ℝ≥0, {f | z ≤ f t}
  have hA : MeasurableSet A :=
    (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet
  have hEq : {p : R3 × RadialWienerCoordinates | shiftedRadialWienerMinimum p.1 p.2 < z} =
      ((fun p : R3 × RadialWienerCoordinates => shiftedRadialWiener p.1 p.2) ⁻¹' A)ᶜ := by
    ext B
    simp only [mem_preimage, mem_compl_iff, A, mem_iInter, mem_ofPred_eq,
      ← shiftedRadialWienerMinimum_le_iff, not_le]
  change MeasurableSet {p : R3 × RadialWienerCoordinates | shiftedRadialWienerMinimum p.1 p.2 < z}
  rw [hEq]
  exact (hA.preimage hPath).compl

private theorem radialWiener_future_eq (s t : ℝ≥0) (B : RadialWienerCoordinates) :
    radialWiener B (s+t) = shiftedRadialWiener
      (radialWienerPastEndpoint 0 s (fun i => wienerPast s (B i)))
      (fun i => wienerFuture s (B i)) t := by
  change ‖originalWienerVector (s+t) B‖ =
    ‖(0+originalWienerVector s B)+originalWienerVector t (fun i => wienerFuture s (B i))‖
  congr 1
  rw [zero_add]
  ext i
  change B i (s+t) - B i 0 = (B i s-B i 0)+((B i (s+t)-B i s)-(B i (s+0)-B i s))
  rw [add_zero]
  ring

private def radialPast (s : ℝ≥0) (B : RadialWienerCoordinates) : PastTuple s :=
  fun i => wienerPast s (B i)

private def radialFuture (s : ℝ≥0) (B : RadialWienerCoordinates) : RadialWienerCoordinates :=
  fun i => wienerFuture s (B i)

private theorem measurable_radialPast (s : ℝ≥0) : Measurable (radialPast s) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerPast s).comp (measurable_pi_apply i)

private theorem measurable_radialFuture (s : ℝ≥0) : Measurable (radialFuture s) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerFuture s).comp (measurable_pi_apply i)

private theorem measurable_endpoint (s : ℝ≥0) : Measurable (radialWienerPastEndpoint 0 s) := by
  unfold radialWienerPastEndpoint
  apply measurable_const.add
  apply (PiLp.continuous_toLp _ _).measurable.comp
  exact measurable_pi_iff.mpr fun i =>
    ((ContinuousMap.measurable_eval (⟨s,mem_Iic.mpr le_rfl⟩ : Iic s)).comp (measurable_pi_apply i)).sub
    ((ContinuousMap.measurable_eval (⟨0,mem_Iic.mpr zero_le⟩ : Iic s)).comp (measurable_pi_apply i))

private theorem ae_radialPast_endpoint_ne_zero (s : ℝ≥0) (hs : 0 < s) :
    ∀ᵐ X ∂P.map (radialPast s), radialWienerPastEndpoint 0 s X ≠ 0 := by
  let x := radialWienerPastEndpoint 0 s
  have hSet : MeasurableSet {X | x X ≠ 0} :=
    (measurableSet_eq_fun (measurable_endpoint s) measurable_const).compl
  apply (ae_map_iff (measurable_radialPast s).aemeasurable hSet).2
  have hAC : P.map (fun B => radialWiener B s) ≪ volume.restrict (Ioi (0:ℝ)) := by
    rw [original_radialWiener_entrance s hs]
    exact withDensity_absolutelyContinuous _ _
  have hRadius : ∀ᵐ y ∂P.map (fun B => radialWiener B s), y ∈ Ioi (0:ℝ) :=
    hAC.ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_of_ae_map ((ContinuousMap.measurable_eval s).comp
    measurable_radialWiener).aemeasurable hRadius] with B hB
  apply norm_pos_iff.mp
  have hEqual : ‖x (radialPast s B)‖ = radialWiener B s := by
    change ‖(0:R3)+originalWienerVector s B‖ = ‖originalWienerVector s B‖
    rw [zero_add]
  rw [hEqual]
  exact hB

private theorem radialWiener_tailInf_eq (s : ℝ≥0) (B : RadialWienerCoordinates) :
    sInf (radialWiener B '' Ici s) =
      shiftedRadialWienerMinimum (radialWienerPastEndpoint 0 s (radialPast s B)) (radialFuture s B) := by
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : s ≤ t := ht
    have hAdd : s+(t-s) = t := by rw [add_comm, tsub_add_cancel_of_le ht']
    refine ⟨t-s, ?_⟩
    calc
      _ = radialWiener B (s+(t-s)) := (radialWiener_future_eq s (t-s) B).symm
      _ = _ := congrArg (radialWiener B) hAdd
  · rintro ⟨t,rfl⟩
    exact ⟨s+t, mem_Ici.mpr le_self_add, radialWiener_future_eq s t B⟩

private def radialUniform (v : R3) : Measure ℝ :=
  (ENNReal.ofReal ‖v‖)⁻¹ • volume.restrict (Icc 0 ‖v‖)

private def testFuture {A : Type*} (x : A → R3) (φ : A × ℝ → ℝ≥0∞)
    (p : A × RadialWienerCoordinates) : ℝ≥0∞ :=
  φ (p.1, shiftedRadialWienerMinimum (x p.1) p.2)

private theorem measurable_paired_history_test
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    {x : A → B} {g : B × C → D} {φ : A × D → ℝ≥0∞}
    (hx : Measurable x) (hg : Measurable g) (hφ : Measurable φ) :
    Measurable (fun p : A × C => φ (p.1,g (x p.1,p.2))) := by
  let first : A × C → A := Prod.fst
  let second : A × C → C := Prod.snd
  have hFirst : Measurable first := measurable_fst
  have hSecond : Measurable second := measurable_snd
  have hRead : Measurable (fun p : A × C => (x p.1,p.2)) := (hx.comp hFirst).prodMk hSecond
  have hMark : Measurable (fun p : A × C => g (x p.1,p.2)) := hg.comp hRead
  have hBoth : Measurable (fun p : A × C => (p.1,g (x p.1,p.2))) := hFirst.prodMk hMark
  exact hφ.comp hBoth

set_option maxHeartbeats 250000 in
private theorem measurable_testFuture {A : Type*} [MeasurableSpace A]
    (x : A → R3) (hx : Measurable x) (φ : A × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable (testFuture x φ) := by
  unfold testFuture
  exact measurable_paired_history_test (A := A) (B := R3) (C := RadialWienerCoordinates)
    (D := ℝ) (x := x) (g := fun p => shiftedRadialWienerMinimum p.1 p.2) (φ := φ)
    hx measurable_joint_minimum hφ

private theorem expectation_future_of_product {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [SFinite ν] (x : A → R3) (hx : Measurable x) (hPos : ∀ᵐ X ∂ν, x X ≠ 0)
    (φ : A × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ p, testFuture x φ p ∂ν.prod P) =
      ∫⁻ X, ∫⁻ z, φ (X,z) ∂radialUniform (x X) ∂ν := by
  have hMeas : Measurable (testFuture x φ) := measurable_testFuture x hx φ hφ
  rw [lintegral_prod _ hMeas.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hPos] with X hX
  let test (z : ℝ) := φ (X,z)
  let m := shiftedRadialWienerMinimum (x X)
  have hTest : Measurable test := hφ.comp (measurable_const.prodMk measurable_id)
  have hMin : Measurable m := measurable_shiftedRadialWienerMinimum (x X)
  have hLaw : P.map m = radialUniform (x X) := shifted_radialWiener_minimum_law _ hX
  change (∫⁻ B, test (m B) ∂P) = ∫⁻ z, test z ∂radialUniform (x X)
  calc
    _ = ∫⁻ z, test z ∂P.map m := (lintegral_map hTest hMin).symm
    _ = _ := congrArg (fun η : Measure ℝ => ∫⁻ z, test z ∂η) hLaw

private theorem radialPast_futureExpectation (s : ℝ≥0)
    (φ : PastTuple s × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B, φ (radialPast s B,sInf (radialWiener B '' Ici s)) ∂P) =
      ∫⁻ p, testFuture (radialWienerPastEndpoint 0 s) φ p ∂(P.map (radialPast s)).prod P := by
  let A := radialPast s
  let F := radialFuture s
  let x := radialWienerPastEndpoint 0 s
  let ψ := testFuture x φ
  let sample (B : RadialWienerCoordinates) : PastTuple s × RadialWienerCoordinates := (A B,F B)
  have hA : Measurable A := measurable_radialPast s
  have hSample : Measurable sample := hA.prodMk (measurable_radialFuture s)
  have hψ : Measurable ψ := measurable_testFuture x (measurable_endpoint s) φ hφ
  have hLaw : P.map sample = (P.map A).prod P := original_radialWiener_past_future s
  calc
    _ = ∫⁻ B, ψ (sample B) ∂P := by
      apply lintegral_congr
      intro B
      exact congrArg (fun z => φ (A B,z)) (radialWiener_tailInf_eq s B)
    _ = ∫⁻ p, ψ p ∂P.map sample := (lintegral_map hψ hSample).symm
    _ = _ := congrArg (fun η : Measure (PastTuple s × RadialWienerCoordinates) =>
      ∫⁻ p, ψ p ∂η) hLaw

/-- Given the entire earlier radial Wiener history (even the stronger
three-coordinate history), the literal future infimum is uniform on the
interval from zero to the radius at the cut. -/
theorem radialWiener_futureMinimum_lintegral (s : ℝ≥0) (hs : 0 < s)
    (φ : PastTuple s × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B, φ ((fun i => wienerPast s (B i)),sInf (radialWiener B '' Ici s)) ∂P) =
      ∫⁻ X, ∫⁻ z, φ (X,z) ∂((ENNReal.ofReal ‖radialWienerPastEndpoint 0 s X‖)⁻¹ •
        volume.restrict (Icc 0 ‖radialWienerPastEndpoint 0 s X‖))
        ∂P.map (fun B i => wienerPast s (B i)) := by
  let ν := P.map (radialPast s)
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_radialPast s).aemeasurable).2 inferInstance
  let x := radialWienerPastEndpoint 0 s
  have hFirst := radialPast_futureExpectation s φ hφ
  have hSecond := expectation_future_of_product ν x (measurable_endpoint s)
    (ae_radialPast_endpoint_ne_zero s hs) φ hφ
  exact hFirst.trans hSecond

end WP.Probability.Wiener
