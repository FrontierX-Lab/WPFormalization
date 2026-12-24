import Papers.WP.Proof.Probability.OriginalRadialWienerFiniteLaw
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Data.Finset.Sort

/-! On every compact observation interval, the actual three-coordinate
Wiener radius has the positive-height transform of killed one-dimensional
Wiener measure. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set WithLp MeasureTheory WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev P := radialWienerCoordinatesLaw
private abbrev W := standardWienerPathLaw.toMeasure

/-- The literal radius path, starting the three independent Wiener
coordinates at the prescribed vector. -/
def shiftedRadialWiener (v : R3) (B : RadialWienerCoordinates) : WienerPath :=
  ⟨fun t => ‖v + originalWienerVector t B‖, by
    apply Continuous.norm
    apply continuous_const.add
    apply (PiLp.continuous_toLp _ _).comp
    exact continuous_pi fun i => (B i).continuous.sub continuous_const⟩

theorem measurable_shiftedRadialWiener (v : R3) :
    Measurable (shiftedRadialWiener v) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_const.add (measurable_originalWienerVector t)).norm

def shiftedWiener (x : ℝ) (B : WienerPath) : WienerPath :=
  ⟨fun t => x + B t, continuous_const.add B.continuous⟩

theorem measurable_shiftedWiener (x : ℝ) : Measurable (shiftedWiener x) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_const.add (ContinuousMap.measurable_eval t)

private theorem continuousMeasure_ext_of_finset {K : Type*} [TopologicalSpace K]
    [SecondCountableTopology K] [LocallyCompactSpace K] (μ ν : Measure C(K, ℝ))
    [IsFiniteMeasure μ] (hUniv : μ univ = ν univ)
    (h : ∀ (J : Finset K) (U : Set (J → ℝ)), MeasurableSet U →
      μ {f | (fun j : J => f j.val) ∈ U} = ν {f | (fun j : J => f j.val) ∈ U}) :
    μ = ν := by
  let c : C(K, ℝ) → K → ℝ := fun f => f
  let S : Set (Set C(K, ℝ)) := preimage c '' measurableCylinders (fun _ : K => ℝ)
  have hGen : (inferInstance : MeasurableSpace C(K, ℝ)) = MeasurableSpace.generateFrom S := by
    calc
      _ = ⨆ k : K, (inferInstance : MeasurableSpace ℝ).comap (fun f : C(K,ℝ) => f k) :=
        ContinuousMap.measurableSpace_eq_iSup_comap_eval
      _ = (MeasurableSpace.pi : MeasurableSpace (K → ℝ)).comap c := by
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        rfl
      _ = _ := by
        rw [show S = preimage c '' measurableCylinders (fun _ : K => ℝ) from rfl,
          ← MeasurableSpace.comap_generateFrom, generateFrom_measurableCylinders]
  refine ext_of_generate_finite S hGen
    (isPiSystem_measurableCylinders.comap c) ?_ hUniv
  rintro s ⟨s', hs', rfl⟩
  obtain ⟨J, U, hU, rfl⟩ := (mem_measurableCylinders s').mp hs'
  exact h J U hU

private theorem compactWiener_finiteLaw (v : R3) (hv : v ≠ 0) (T : ℝ≥0)
    (J : Finset (Iic T)) (U : Set (J → ℝ)) (hU : MeasurableSet U) :
    (∫⁻ B : RadialWienerCoordinates,
      U.indicator (fun _ => 1) (fun j : J => shiftedRadialWiener v B j.val.val) ∂P) =
      ∫⁻ B in wienerAboveBarrier T ‖v‖, ENNReal.ofReal ((‖v‖+B T)/‖v‖) *
        U.indicator (fun _ => 1) (fun j : J => ‖v‖ + B j.val.val) ∂W := by
  classical
  let S : Finset ℝ≥0 := insert 0 (insert T (J.image Subtype.val))
  have h0 : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
  have hT : T ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hPos : 0 < S.card := Finset.card_pos.mpr ⟨0,h0⟩
  let n := S.card-1
  have hCard : S.card = n+1 := by dsimp [n]; omega
  let e := S.orderIsoOfFin hCard
  let τ := S.orderEmbOfFin hCard
  have hMono : StrictMono τ := τ.strictMono
  have hHigh (x : S) : x.val ≤ T := by
    rcases Finset.mem_insert.mp x.property with hx | hx
    · rw [hx]; exact zero_le
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact hx.le
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hx
    rw [← hj]
    exact j.property
  have hStart : τ 0 = 0 := by
    apply le_antisymm _ zero_le
    let j := e.symm ⟨0,h0⟩
    have hj : τ j = 0 := congrArg Subtype.val (e.apply_symm_apply ⟨0,h0⟩)
    exact (hMono.monotone (Fin.zero_le j)).trans_eq hj
  have hEnd : τ (Fin.last n) = T := by
    apply le_antisymm (hHigh (e (Fin.last n)))
    let j := e.symm ⟨T,hT⟩
    have hj : τ j = T := congrArg Subtype.val (e.apply_symm_apply ⟨T,hT⟩)
    exact hj.ge.trans (hMono.monotone (Fin.le_last j))
  let jTime (j : J) : S := ⟨j.val.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩))⟩
  let read (a : Fin (n+1) → ℝ) (j : J) := a (e.symm (jTime j))
  have hRead : Measurable read := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let φ (a : Fin (n+1) → ℝ) := U.indicator (fun _ => (1 : ℝ≥0∞)) (read a)
  have hφ : Measurable φ := (measurable_const.indicator hU).comp hRead
  have he (j : J) : τ (e.symm (jTime j)) = j.val.val :=
    congrArg Subtype.val (e.apply_symm_apply (jTime j))
  have h := shifted_radialWiener_finiteLaw v hv n τ hStart hMono φ hφ
  -- An ordered finite list contains both endpoints and every observed time.
  have hR (B : RadialWienerCoordinates) :
      φ (fun i => ‖v+originalWienerVector (τ i) B‖) =
        U.indicator (fun _ => 1) (fun j : J => shiftedRadialWiener v B j.val.val) := by
    unfold φ read
    congr 1
    funext j
    change ‖v+originalWienerVector (τ (e.symm (jTime j))) B‖ = _
    rw [he]
    rfl
  have hW (B : WienerPath) :
      φ (fun i => ‖v‖+B (τ i)) = U.indicator (fun _ => 1) (fun j : J => ‖v‖+B j.val.val) := by
    unfold φ read
    congr 1
    funext j
    change ‖v‖+B (τ (e.symm (jTime j))) = _
    rw [he]
  change (∫⁻ B, φ (fun i => ‖v+originalWienerVector (τ i) B‖) ∂P) =
    ∫⁻ B in wienerAboveBarrier (τ (Fin.last n)) ‖v‖,
      ENNReal.ofReal ((‖v‖+B (τ (Fin.last n)))/‖v‖) * φ (fun i => ‖v‖+B (τ i)) ∂W at h
  simpa only [hR, hW, hEnd] using h

/-- The compact path law of the shifted radius on the original Wiener
source is the killed Wiener path law weighted by the terminal height
divided by the initial height. -/
theorem shifted_radialWiener_compactPathLaw (v : R3) (hv : v ≠ 0) (T : ℝ≥0) :
    P.map (fun B => wienerPast T (shiftedRadialWiener v B)) =
      ((W.restrict (wienerAboveBarrier T ‖v‖)).withDensity
        (fun B => ENNReal.ofReal ((‖v‖+B T)/‖v‖))).map
          (fun B => wienerPast T (shiftedWiener ‖v‖ B)) := by
  let f := wienerPast T ∘ shiftedRadialWiener v
  let g := wienerPast T ∘ shiftedWiener ‖v‖
  let k (B : WienerPath) := ENNReal.ofReal ((‖v‖+B T)/‖v‖)
  have hf : Measurable f := (measurable_wienerPast T).comp (measurable_shiftedRadialWiener v)
  have hg : Measurable g := (measurable_wienerPast T).comp (measurable_shiftedWiener ‖v‖)
  have hk : Measurable k := ((measurable_const.add
    (ContinuousMap.measurable_eval T)).div_const ‖v‖).ennreal_ofReal
  change P.map f = ((W.restrict (wienerAboveBarrier T ‖v‖)).withDensity k).map g
  have hEvent (J : Finset (Iic T)) (U : Set (J → ℝ)) (hU : MeasurableSet U) :
      (P.map f) {p | (fun j : J => p j.val) ∈ U} =
        (((W.restrict (wienerAboveBarrier T ‖v‖)).withDensity k).map g)
          {p | (fun j : J => p j.val) ∈ U} := by
    let E : Set C(Iic T, ℝ) := {p | (fun j : J => p j.val) ∈ U}
    have hE : MeasurableSet E :=
      (measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _ : Measurable
        (fun (p : C(Iic T, ℝ)) (j : J) => p j.val)) hU
    have he : Measurable (E.indicator (1 : C(Iic T, ℝ) → ℝ≥0∞)) := measurable_const.indicator hE
    change (P.map f) E = (((W.restrict (wienerAboveBarrier T ‖v‖)).withDensity k).map g) E
    rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE,
      lintegral_map he hf, lintegral_map he hg]
    have hTest : Measurable (fun B => E.indicator 1 (g B)) := he.comp hg
    rw [lintegral_withDensity_eq_lintegral_mul _ hk hTest]
    exact compactWiener_finiteLaw v hv T J U hU
  let _ : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (by
    rw [show Iic T = Icc 0 T by ext t; simp [zero_le]]
    exact isCompact_Icc)
  let _ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  apply continuousMeasure_ext_of_finset _ _ _ hEvent
  simpa only [Set.mem_univ, Set.ofPred_true] using
    hEvent ∅ univ MeasurableSet.univ

end WP.Probability.Wiener
