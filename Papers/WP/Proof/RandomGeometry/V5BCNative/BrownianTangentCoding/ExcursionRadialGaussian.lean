import Papers.WP.Proof.Probability.StrongWienerHolder
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerEscape

/-! The marginals and path regularity of the same radial bridge used in
the native normalized excursion probability. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory WithLp WP.Probability.Wiener
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

private abbrev WienerPath := C(ℝ≥0, ℝ)

private def bridgeVariance (t : ℝ) : ℝ≥0 := t.toNNReal * (1-t).toNNReal

private theorem bridgeVariance_coe (t : ℝ) (ht : t ∈ Icc 0 1) :
    (bridgeVariance t : ℝ) = t * (1-t) := by
  simp only [bridgeVariance, NNReal.coe_mul, Real.coe_toNNReal _ ht.1,
    Real.coe_toNNReal _ (sub_nonneg.mpr ht.2)]

private theorem unit_bridge_marginal (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasLaw (fun w : WienerPath => w t.toNNReal - t * w 1)
      (gaussianReal 0 (bridgeVariance t)) standardWienerPathLaw.toMeasure := by
  let q := t.toNNReal
  let μ := standardWienerPathLaw.toMeasure
  let B (r : ℝ≥0) (w : WienerPath) := w r
  have hB : IsPreBrownianReal B μ :=
    coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  have hq : q ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    simpa only [q, Real.coe_toNNReal _ ht.1, NNReal.coe_one] using ht.2
  have hqsum : q+(1-q) = 1 := by rw [add_comm, tsub_add_cancel_of_le hq]
  let L (w : WienerPath) := w q
  let R (w : WienerPath) := w 1 - w q
  have hL : HasLaw L (gaussianReal 0 q) μ := hB.hasLaw_eval q
  have hR : HasLaw R (gaussianReal 0 (1-q)) μ := by
    have h := (hB.shift q).hasLaw_eval (1-q)
    change HasLaw (fun w : WienerPath => w (q+(1-q)) - w q) (gaussianReal 0 (1-q)) μ at h
    simpa only [hqsum] using h
  have hInd : IndepFun L R μ := by
    have h := (hB.indepFun_shift q).comp
      (measurable_pi_apply (1-q)) (measurable_pi_apply (⟨q, mem_Iic.mpr le_rfl⟩ : Iic q))
    change IndepFun (fun w : WienerPath => w (q+(1-q)) - w q) L μ at h
    rw [hqsum] at h
    exact h.symm
  have hScaled := hInd.comp
    (show Measurable (fun x : ℝ => (1-t)*x) from by fun_prop)
    (show Measurable (fun x : ℝ => (-t)*x) from by fun_prop)
  have hSum := gaussianReal_add_gaussianReal_of_indepFun hScaled
    (gaussianReal_const_mul hL (1-t)) (gaussianReal_const_mul hR (-t))
  have hfun : ((fun x => (1-t)*x) ∘ L) + ((fun x => (-t)*x) ∘ R) =
      (fun w : WienerPath => w q - t * w 1) := by
    funext w
    simp only [L, R, Pi.add_apply, Function.comp_apply]
    ring
  rw [hfun, mul_zero, mul_zero, add_zero] at hSum
  have hVar : NNReal.mk ((1-t)^2) (sq_nonneg _) * q +
      NNReal.mk ((-t)^2) (sq_nonneg _) * (1-q) = bridgeVariance t := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sub hq,
      NNReal.coe_one, q, Real.coe_toNNReal _ ht.1, bridgeVariance_coe _ ht]
    ring
  rw [hVar] at hSum
  exact ⟨by fun_prop, hSum⟩

/-- A small native excursion radius forces three simultaneous small
bridge coordinates in the same original Wiener product space. -/
theorem normalizedExcursion_small_radius_le (t : ℝ) (ht : t ∈ Ioo 0 1) (r : ℝ) :
    normalizedExcursionRadialBridgeLaw.toMeasure {e : C(ℝ, ℝ) | e t ≤ r} ≤
      (ENNReal.ofReal (2*r / Real.sqrt (t*(1-t)))) ^ (3 : ℕ) := by
  let S := (fun w : WienerPath => w t.toNNReal - t*w 1) ⁻¹' Icc (-r) r
  have hμ : normalizedExcursionRadialBridgeLaw.toMeasure =
      radialWienerCoordinatesLaw.map excursionRadialBridge := rfl
  rw [hμ, Measure.map_apply measurable_excursionRadialBridge
    (measurableSet_le (ContinuousMap.measurable_eval t) measurable_const)]
  have hIncl : excursionRadialBridge ⁻¹' {e : C(ℝ, ℝ) | e t ≤ r} ⊆
      univ.pi (fun _ : Fin 3 => S) := by
    intro B hB
    change excursionRadialBridge B t ≤ r at hB
    rw [excursionRadialBridge_apply_of_mem B ⟨ht.1.le, ht.2.le⟩] at hB
    refine mem_pi.mpr fun i _ => abs_le.mp ?_
    have hCoord := PiLp.norm_apply_le
      (toLp 2 (fun j : Fin 3 => B j t.toNNReal - t*B j 1)) i
    rw [Real.norm_eq_abs, PiLp.toLp_apply] at hCoord
    exact hCoord.trans hB
  refine (measure_mono hIncl).trans ?_
  change (Measure.pi (fun _ : Fin 3 => standardWienerPathLaw.toMeasure))
    (univ.pi fun _ : Fin 3 => S) ≤ _
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply pow_le_pow_left'
  · dsimp only [S]
    have hLaw := unit_bridge_marginal t ⟨ht.1.le, ht.2.le⟩
    rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Icc, hLaw.map_eq]
    rw [← bridgeVariance_coe t ⟨ht.1.le, ht.2.le⟩]
    apply gaussianReal_zero_small_interval
    exact ne_of_gt (mul_pos (Real.toNNReal_pos.mpr ht.1) (Real.toNNReal_pos.mpr (sub_pos.mpr ht.2)))

private lemma measurableSet_strongExcursionHolder :
    MeasurableSet {e : C(ℝ, ℝ) | ∃ K : ℝ≥0, HolderOnWith K (3/8) e (Icc 0 1)} := by
  let J : Set ℝ := Icc 0 1
  have hClosed (K : ℝ≥0) : IsClosed {e : C(ℝ, ℝ) | HolderOnWith K (3/8) e J} := by
    have heq : {e : C(ℝ, ℝ) | HolderOnWith K (3/8) e J} =
        ⋂ x : J, ⋂ y : J, {e : C(ℝ, ℝ) | edist (e x) (e y) ≤
          (K : ℝ≥0∞) * edist (x : ℝ) (y : ℝ) ^ (↑(3/8 : ℝ≥0) : ℝ)} := by
      ext e
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h x y
        exact h.edist_le x.property y.property
      · intro h x hx y hy
        exact h ⟨x,hx⟩ ⟨y,hy⟩
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le (by fun_prop) continuous_const
  have heq : {e : C(ℝ, ℝ) | ∃ K : ℝ≥0, HolderOnWith K (3/8) e (Icc 0 1)} =
      ⋃ K : ℕ, {e : C(ℝ, ℝ) | HolderOnWith (K : ℝ≥0) (3/8) e J} := by
    ext e
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨K,hK⟩
      obtain ⟨n, hn⟩ := exists_nat_ge K
      exact ⟨n,hK.mono_const hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,hn⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n => (hClosed n).measurableSet

/-- The native normalized excursion retains the same stronger Hölder
regularity on its actual compact unit duration. -/
theorem ae_strongHolder_normalizedExcursion :
    ∀ᵐ e : C(ℝ, ℝ) ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      ∃ K : ℝ≥0, HolderOnWith K (3/8) e (Icc 0 1) := by
  change ∀ᵐ e : C(ℝ, ℝ) ∂radialWienerCoordinatesLaw.map excursionRadialBridge,
    ∃ K : ℝ≥0, HolderOnWith K (3/8) e (Icc 0 1)
  refine (ae_map_iff measurable_excursionRadialBridge.aemeasurable
    measurableSet_strongExcursionHolder).mpr ?_
  have hAt (i : Fin 3) : ∀ᵐ B ∂radialWienerCoordinatesLaw,
      ∃ K : ℝ≥0, HolderOnWith K (3/8) (B i) (Icc 0 1) :=
    (measurePreserving_eval (fun _ : Fin 3 => standardWienerPathLaw.toMeasure) i).quasiMeasurePreserving.ae
      (ae_holder_three_eighths_standardWienerPathLaw 1)
  filter_upwards [ae_all_iff.mpr hAt] with B hB
  exact holderOnWith_excursionRadialBridge B
    ((div_le_iff₀ (by positivity : (0 : ℝ≥0) < 8)).mpr (by norm_num)) hB

/-- The exact radial marginal is the norm of the three independent
Gaussian bridge coordinates, with the same variance as each literal
bridge coordinate. -/
theorem normalizedExcursionRadialBridgeLaw_eval_gaussianNorm (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map (fun e => e t) =
      (Measure.pi (fun _ : Fin 3 => gaussianReal 0 (t * (1 - t)).toNNReal)).map
        (fun v : Fin 3 → ℝ => ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖) := by
  let f (w : WienerPath) := w t.toNNReal - t * w 1
  let r (v : Fin 3 → ℝ) := ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖
  let g (B : RadialWienerCoordinates) : Fin 3 → ℝ := fun i => f (B i)
  have hf : Measurable f := by unfold f; fun_prop
  have hr : Measurable r := ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).norm).measurable
  have hg : Measurable g := measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  have hμ : normalizedExcursionRadialBridgeLaw.toMeasure =
      radialWienerCoordinatesLaw.map excursionRadialBridge := rfl
  have hRead : (fun e : C(ℝ, ℝ) => e t) ∘ excursionRadialBridge = r ∘ g :=
    funext fun B => excursionRadialBridge_apply_of_mem B ht
  rw [hμ, Measure.map_map (ContinuousMap.measurable_eval t) measurable_excursionRadialBridge,
    hRead, ← Measure.map_map hr hg]
  have hG : radialWienerCoordinatesLaw.map g =
      Measure.pi (fun _ : Fin 3 => gaussianReal 0 (bridgeVariance t)) := by
    change (Measure.pi (fun _ : Fin 3 => standardWienerPathLaw.toMeasure)).map g = _
    rw [Measure.pi_map_pi (f := fun _ : Fin 3 => f) (fun _ => hf.aemeasurable)]
    congr 1
    funext _
    exact (unit_bridge_marginal t ht).map_eq
  rw [hG]
  have hVar : bridgeVariance t = (t * (1 - t)).toNNReal := by
    apply NNReal.eq
    rw [bridgeVariance_coe t ht, Real.coe_toNNReal _ (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
  rw [hVar]

/-- At complementary times the normalized radial excursion has the
same one-time law on the original path measure. -/
theorem normalizedExcursionRadialBridgeLaw_eval_reverse (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map (fun e => e t) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map (fun e => e (1 - t)) := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  rw [normalizedExcursionRadialBridgeLaw_eval_gaussianNorm t ht,
    normalizedExcursionRadialBridgeLaw_eval_gaussianNorm (1 - t) ht']
  rw [show (1 - t) * (1 - (1 - t)) = t * (1 - t) by ring]

end WP.V5.Brownian.TangentCoding
