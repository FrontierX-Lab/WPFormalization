import Papers.WP.Proof.Probability.OriginalRadialWienerMarkov
import Papers.WP.Proof.Probability.OriginalWienerKilledMarkov

/-! At finitely many actual chronological times, the original radial
Wiener law is the positive-height transform of the killed Wiener law. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

open Set WithLp MeasureTheory ProbabilityTheory WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure
private abbrev P := radialWienerCoordinatesLaw

private theorem measurable_snoc {A : Type} [MeasurableSpace A] {n : ℕ} :
    Measurable (fun p : (Fin n → A) × A => Fin.snoc (α := fun _ : Fin (n+1) => A) p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : ((Fin n → A) × A) → A))
  · have hEval : Measurable ((fun f : Fin n → A => f j) ∘
        (Prod.fst : (Fin n → A) × A → (Fin n → A))) :=
      (measurable_pi_apply j).comp measurable_fst
    have hPoint : (fun p : (Fin n → A) × A =>
        Fin.snoc (α := fun _ : Fin (n+1) => A) p.1 p.2 j.castSucc) =
          (fun f : Fin n → A => f j) ∘ Prod.fst := by
      funext p
      exact Fin.snoc_castSucc _ _ _
    rwa [hPoint]

private def stepDensity (t : ℝ≥0) (x y : ℝ) : ℝ≥0∞ :=
  (gaussianPDF x t y - gaussianPDF (-x) t y) * ENNReal.ofReal (y/x)

private theorem measurable_stepDensity (t : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => stepDensity t p.1 p.2) := by
  unfold stepDensity gaussianPDF gaussianPDFReal
  fun_prop

private def stepTest {n : ℕ} (t : ℝ≥0) (φ : (Fin (n+2) → ℝ) → ℝ≥0∞)
    (u : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ici (0:ℝ), stepDensity t (u (Fin.last n)) y * φ (Fin.snoc u y)

private theorem measurable_stepTest {n : ℕ} (t : ℝ≥0) (φ : (Fin (n+2) → ℝ) → ℝ≥0∞)
    (hφ : Measurable φ) : Measurable (stepTest t φ) := by
  let a (p : (Fin (n+1) → ℝ) × ℝ) : ℝ := p.1 (Fin.last n)
  have ha : Measurable a := by
    change Measurable ((fun x : Fin (n+1) → ℝ => x (Fin.last n)) ∘ Prod.fst)
    exact (measurable_pi_apply (Fin.last n)).comp measurable_fst
  let b : (Fin (n+1) → ℝ) × ℝ → ℝ × ℝ := fun p => (a p,p.2)
  have hb : Measurable b := ha.prodMk measurable_snd
  have hD := (measurable_stepDensity t).comp hb
  have hT := hφ.comp (measurable_snoc (A := ℝ) (n := n+1))
  have hL := (hD.mul hT).lintegral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ici 0))
  exact hL

private theorem stepTest_eq {n : ℕ} (t : ℝ≥0) (ht : 0 < t) (φ : (Fin (n+2) → ℝ) → ℝ≥0∞)
    (hφ : Measurable φ) (u : Fin (n+1) → ℝ) (hu : 0 ≤ u (Fin.last n)) :
    stepTest t φ u = ∫⁻ y, φ (Fin.snoc u y) ∂(killedWienerEndpoint t (u (Fin.last n))).withDensity
      (fun y => ENNReal.ofReal (y/u (Fin.last n))) := by
  let x := u (Fin.last n)
  let f (y : ℝ) := gaussianPDF x t y - gaussianPDF (-x) t y
  let g (y : ℝ) := ENNReal.ofReal (y/x)
  let Ψ (y : ℝ) := φ (Fin.snoc u y)
  have hf : Measurable f := (measurable_gaussianPDF _ _).sub (measurable_gaussianPDF _ _)
  have hg : Measurable g := by unfold g; fun_prop
  have hΨ : Measurable Ψ := hφ.comp (measurable_snoc.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ y in Ici (0:ℝ), (f y*g y)*Ψ y) =
    ∫⁻ y, Ψ y ∂(killedWienerEndpoint t x).withDensity g
  rw [killedWienerEndpoint_eq_withDensity t ht x hu, ← withDensity_mul _ hf hg,
    lintegral_withDensity_eq_lintegral_mul _ (hf.mul hg) hΨ]
  rfl

private theorem killedWienerEndpoint_zero (t : ℝ≥0) (ht : 0 < t) : killedWienerEndpoint t 0 = 0 := by
  rw [killedWienerEndpoint_eq_withDensity t ht 0 le_rfl]
  simp

private theorem stepTest_weight {n : ℕ} (t : ℝ≥0) (ht : 0 < t) (x : ℝ) (hx : 0 < x)
    (φ : (Fin (n+2) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (u : Fin (n+1) → ℝ)
    (hu : 0 ≤ u (Fin.last n)) :
    ENNReal.ofReal (u (Fin.last n)/x) * stepTest t φ u =
      ∫⁻ y, ENNReal.ofReal (y/x) * φ (Fin.snoc u y) ∂killedWienerEndpoint t (u (Fin.last n)) := by
  let a := u (Fin.last n)
  let g (y : ℝ) := ENNReal.ofReal (y/a)
  let Ψ (y : ℝ) := φ (Fin.snoc u y)
  have hg : Measurable g := by unfold g; fun_prop
  have hΨ : Measurable Ψ := hφ.comp (measurable_snoc.comp (measurable_const.prodMk measurable_id))
  rw [stepTest_eq t ht φ hφ u hu]
  change ENNReal.ofReal (a/x) * ∫⁻ y, Ψ y ∂(killedWienerEndpoint t a).withDensity g =
    ∫⁻ y, ENNReal.ofReal (y/x) * Ψ y ∂killedWienerEndpoint t a
  rcases eq_or_lt_of_le hu with he | hp
  · have hZero : a = 0 := he.symm
    rw [hZero, killedWienerEndpoint_zero t ht]
    simp
  · have hpos : 0 < a := hp
    rw [lintegral_withDensity_eq_lintegral_mul _ hg hΨ, ← lintegral_const_mul _ (hg.mul hΨ)]
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (a/x) * (ENNReal.ofReal (y/a) * Ψ y) =
      ENNReal.ofReal (y/x) * Ψ y
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hpos.le hx.le)]
    congr 2
    field_simp [hpos.ne', hx.ne']

private theorem originalWienerVector_zero (B : RadialWienerCoordinates) :
    originalWienerVector 0 B = (0:R3) := by
  unfold originalWienerVector
  simp only [sub_self]
  change toLp 2 (0 : Fin 3 → ℝ) = 0
  exact toLp_zero 2

private def radialTuple {n : ℕ} (v : R3) (τ : Fin n → ℝ≥0) (B : RadialWienerCoordinates) :
    Fin n → ℝ := fun i => ‖v+originalWienerVector (τ i) B‖

private def wienerTuple {n : ℕ} (x : ℝ) (τ : Fin n → ℝ≥0) (B : WienerPath) : Fin n → ℝ :=
  fun i => x+B (τ i)

private theorem radial_finiteLaw_zero (v : R3) (hv : v ≠ 0) (τ : Fin 1 → ℝ≥0)
    (hτ : τ 0 = 0) (φ : (Fin 1 → ℝ) → ℝ≥0∞) :
    (∫⁻ B, φ (radialTuple v τ B) ∂P) =
      ∫⁻ B in wienerAboveBarrier (τ (Fin.last 0)) ‖v‖,
        ENNReal.ofReal (wienerTuple ‖v‖ τ B (Fin.last 0)/‖v‖) *
          φ (wienerTuple ‖v‖ τ B) ∂W := by
  let x := ‖v‖
  have hx : 0 < x := norm_pos_iff.mpr hv
  have hTimes (i : Fin 1) : τ i = 0 := (congrArg τ (Subsingleton.elim i 0)).trans hτ
  have hRad (B : RadialWienerCoordinates) : radialTuple v τ B = (fun _ => x) := by
    funext i
    change ‖v+originalWienerVector (τ i) B‖ = ‖v‖
    rw [hTimes, originalWienerVector_zero, add_zero]
  have hW0 := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hAlive : ∀ᵐ B ∂W, B ∈ wienerAboveBarrier (τ (Fin.last 0)) x := by
    filter_upwards [hW0] with B hB
    intro t ht
    have ht0 : t = 0 := le_antisymm (ht.trans_eq (hTimes _)) zero_le
    rw [ht0, hB, add_zero]
    exact hx.le
  have hConst : (fun B : WienerPath =>
      ENNReal.ofReal (wienerTuple x τ B (Fin.last 0)/x) * φ (wienerTuple x τ B)) =ᵐ[W]
      fun _ => φ (fun _ => x) := by
    filter_upwards [hW0] with B hB
    have hW : wienerTuple x τ B = (fun _ => x) := by
      funext i
      change x+B (τ i) = x
      rw [hTimes, hB, add_zero]
    change ENNReal.ofReal (wienerTuple x τ B (Fin.last 0)/x) * φ (wienerTuple x τ B) = _
    rw [hW, div_self hx.ne', ENNReal.ofReal_one, one_mul]
  rw [Measure.restrict_eq_self_of_ae_mem hAlive, lintegral_congr_ae hConst]
  simp only [hRad, lintegral_const, measure_univ, mul_one]

private theorem measurable_killed_endpoint_integral {A : Type} [MeasurableSpace A]
    (t : ℝ≥0) (a : A → ℝ) (ha : Measurable a) (φ : A × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable (fun p => ∫⁻ y, φ (p,y) ∂killedWienerEndpoint t (a p)) := by
  let C : Set (ℝ × WienerPath) := {p | p.2 ∈ wienerAboveBarrier t p.1}
  have hC : MeasurableSet C := by
    rw [show C = ⋂ u : Iic t, {p : ℝ × WienerPath | 0 ≤ p.1+p.2 u.val} by
      ext p
      simp only [C, wienerAboveBarrier, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h u => h u.val u.property, fun h u hu => h ⟨u,hu⟩⟩]
    exact (isClosed_iInter fun u => isClosed_le continuous_const (by fun_prop)).measurableSet
  let S : Set (A × WienerPath) := (Prod.map a id) ⁻¹' C
  let f (p : A × WienerPath) := φ (p.1, a p.1 + p.2 t)
  have hm : MeasurableSet S := hC.preimage (ha.prodMap measurable_id)
  have hf : Measurable f := hφ.comp (measurable_fst.prodMk
    ((ha.comp measurable_fst).add ((ContinuousMap.measurable_eval t).comp measurable_snd)))
  have h : (fun p => ∫⁻ y, φ (p,y) ∂killedWienerEndpoint t (a p)) =
      fun p => ∫⁻ B, S.indicator f (p,B) ∂W := by
    funext p
    have hSec : Measurable (fun y => φ (p,y)) := hφ.comp (measurable_const.prodMk measurable_id)
    rw [killedWienerEndpoint_lintegral t (a p) _ hSec,
      ← lintegral_indicator (measurableSet_wienerAboveBarrier t (a p))]
    apply lintegral_congr
    intro B
    by_cases hB : B ∈ wienerAboveBarrier t (a p)
    · rw [indicator_of_mem hB, indicator_of_mem (show (p,B) ∈ S from hB)]
    · rw [indicator_of_notMem hB, indicator_of_notMem (show (p,B) ∉ S from hB)]
  rw [h]
  exact (hf.indicator hm).lintegral_prod_right'

private theorem snoc_castSucc_eq {A : Type} {n : ℕ} (u : Fin (n+1) → A) :
    Fin.snoc (u ∘ Fin.castSucc) (u (Fin.last n)) = u := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc, Function.comp_apply]

/-- The original radial process and the weighted original surviving Wiener
paths agree on every chronological finite list, including the terminal time. -/
theorem shifted_radialWiener_finiteLaw (v : R3) (hv : v ≠ 0) (n : ℕ) :
    ∀ (τ : Fin (n+1) → ℝ≥0), τ 0 = 0 → StrictMono τ →
    ∀ (φ : (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable φ →
    (∫⁻ B, φ (radialTuple v τ B) ∂P) =
      ∫⁻ B in wienerAboveBarrier (τ (Fin.last n)) ‖v‖,
        ENNReal.ofReal (wienerTuple ‖v‖ τ B (Fin.last n)/‖v‖) * φ (wienerTuple ‖v‖ τ B) ∂W := by
  induction n with
  | zero =>
    intro τ h0 _ φ _
    exact radial_finiteLaw_zero v hv τ h0 φ
  | succ n ih =>
    intro τ h0 hMono φ hφ
    let x := ‖v‖
    have hx : 0 < x := norm_pos_iff.mpr hv
    let σ : Fin (n+1) → ℝ≥0 := τ ∘ Fin.castSucc
    have hσ : StrictMono σ := hMono.comp Fin.strictMono_castSucc
    have hσ0 : σ 0 = 0 := h0
    let s := σ (Fin.last n)
    let T := τ (Fin.last (n+1))
    let t := T-s
    have hsT : s < T := hMono (Fin.castSucc_lt_last (Fin.last n))
    have ht : 0 < t := tsub_pos_of_lt hsT
    have hsAdd : s+t = T := by dsimp [t]; rw [add_comm, tsub_add_cancel_of_le hsT.le]
    let point (i : Fin (n+1)) : Iic s := ⟨σ i, mem_Iic.mpr (hσ.monotone (Fin.le_last i))⟩
    let origin : Iic s := ⟨0, mem_Iic.mpr zero_le⟩
    let R (X : Fin 3 → C(Iic s,ℝ)) (i : Fin (n+1)) :=
      ‖v+toLp 2 (fun j => X j (point i)-X j origin)‖
    let H (X : C(Iic s,ℝ)) (i : Fin (n+1)) := x+X (point i)
    let φR (p : (Fin 3 → C(Iic s,ℝ)) × ℝ) := φ (Fin.snoc (R p.1) p.2)
    let φW (p : C(Iic s,ℝ) × ℝ) := ENNReal.ofReal (p.2/x) * φ (Fin.snoc (H p.1) p.2)
    have hR : Measurable R := by
      apply measurable_pi_iff.mpr
      intro i
      apply Measurable.norm
      apply measurable_const.add
      apply (PiLp.continuous_toLp _ _).measurable.comp
      refine measurable_pi_iff.mpr fun j => ?_
      exact ((ContinuousMap.measurable_eval (point i)).comp (measurable_pi_apply j)).sub
        ((ContinuousMap.measurable_eval origin).comp (measurable_pi_apply j))
    have hH : Measurable H := measurable_pi_iff.mpr fun i =>
      measurable_const.add (ContinuousMap.measurable_eval (point i))
    have hφR : Measurable φR := hφ.comp
      (measurable_snoc.comp ((hR.comp measurable_fst).prodMk measurable_snd))
    have hφW : Measurable φW := Measurable.mul (by fun_prop)
      (hφ.comp (measurable_snoc.comp ((hH.comp measurable_fst).prodMk measurable_snd)))
    let AR (B : RadialWienerCoordinates) : Fin 3 → C(Iic s,ℝ) := fun j => wienerPast s (B j)
    have hAR : Measurable AR := measurable_pi_iff.mpr fun j =>
      (measurable_wienerPast s).comp (measurable_pi_apply j)
    have hRhist (B : RadialWienerCoordinates) : R (AR B) = radialTuple v σ B := rfl
    have hWhist (B : WienerPath) : H (wienerPast s B) = wienerTuple x σ B := rfl
    have hRlast (X : Fin 3 → C(Iic s,ℝ)) : R X (Fin.last n) = ‖radialWienerPastEndpoint v s X‖ := rfl
    have hStep : Measurable (stepTest t φ) := measurable_stepTest t φ hφ
    let S : Set C(Iic s,ℝ) := {X | ∀ u, 0 ≤ x+X u}
    let a (X : C(Iic s,ℝ)) := x+X (⟨s,mem_Iic.mpr le_rfl⟩ : Iic s)
    have ha : Measurable a := measurable_const.add (ContinuousMap.measurable_eval _)
    have hS : MeasurableSet S := by
      rw [show S = ⋂ u : Iic s, {X : C(Iic s,ℝ) | 0 ≤ x+X u} by ext X; simp [S]]
      exact (isClosed_iInter fun u => isClosed_le continuous_const (by fun_prop)).measurableSet
    have hKillTest : Measurable (fun X => ∫⁻ y, φW (X,y) ∂killedWienerEndpoint t (a X)) :=
      measurable_killed_endpoint_integral t a ha φW hφW
    have hRad := shifted_radialWiener_markov_lintegral v s t (.inl hv) ht φR hφR
    rw [hsAdd] at hRad
    have hKill := killedWiener_markov_lintegral x s t φW hφW
    rw [hsAdd] at hKill
    change (∫⁻ B in wienerAboveBarrier T x, φW (wienerPast s B,x+B T) ∂W) =
      ∫⁻ X, S.indicator (fun X => ∫⁻ y, φW (X,y) ∂killedWienerEndpoint t (a X)) X
        ∂W.map (wienerPast s) at hKill
    calc
      _ = ∫⁻ B, φR (AR B, ‖v+originalWienerVector T B‖) ∂P := by
        apply lintegral_congr
        intro B
        change φ (radialTuple v τ B) = φ (Fin.snoc (R (AR B)) (‖v+originalWienerVector T B‖))
        rw [hRhist]
        exact congrArg φ (snoc_castSucc_eq (radialTuple v τ B)).symm
      _ = ∫⁻ X, ∫⁻ y, φR (X,y) ∂(killedWienerEndpoint t ‖radialWienerPastEndpoint v s X‖).withDensity
          (fun u => ENNReal.ofReal (u/‖radialWienerPastEndpoint v s X‖)) ∂P.map AR := hRad
      _ = ∫⁻ X, stepTest t φ (R X) ∂P.map AR := by
        apply lintegral_congr
        intro X
        rw [stepTest_eq t ht φ hφ (R X) (norm_nonneg _), hRlast]
      _ = ∫⁻ B, stepTest t φ (radialTuple v σ B) ∂P := lintegral_map (hStep.comp hR) hAR
      _ = ∫⁻ B in wienerAboveBarrier s x,
          ENNReal.ofReal (wienerTuple x σ B (Fin.last n)/x) * stepTest t φ (wienerTuple x σ B) ∂W :=
        ih σ hσ0 hσ _ hStep
      _ = ∫⁻ B in wienerAboveBarrier s x,
          ∫⁻ y, φW (wienerPast s B,y) ∂killedWienerEndpoint t (a (wienerPast s B)) ∂W := by
        apply setLIntegral_congr_fun (measurableSet_wienerAboveBarrier s x)
        intro B hB
        have hPos : 0 ≤ wienerTuple x σ B (Fin.last n) := hB s le_rfl
        change ENNReal.ofReal (wienerTuple x σ B (Fin.last n)/x) * stepTest t φ (wienerTuple x σ B) = _
        rw [stepTest_weight t ht x hx φ hφ _ hPos]
        rfl
      _ = ∫⁻ X, S.indicator (fun X => ∫⁻ y, φW (X,y) ∂killedWienerEndpoint t (a X)) X
          ∂W.map (wienerPast s) := by
        rw [lintegral_map (hKillTest.indicator hS) (measurable_wienerPast s),
          ← lintegral_indicator (measurableSet_wienerAboveBarrier s x)]
        apply lintegral_congr
        intro B
        have hSet : wienerPast s B ∈ S ↔ B ∈ wienerAboveBarrier s x :=
          ⟨fun h u hu => h ⟨u,hu⟩, fun h u => h u.val u.property⟩
        by_cases hB : B ∈ wienerAboveBarrier s x
        · rw [indicator_of_mem hB, indicator_of_mem (hSet.mpr hB)]
        · rw [indicator_of_notMem hB, indicator_of_notMem (hSet.not.mpr hB)]
      _ = ∫⁻ B in wienerAboveBarrier T x, φW (wienerPast s B,x+B T) ∂W := hKill.symm
      _ = _ := by
        apply setLIntegral_congr_fun (measurableSet_wienerAboveBarrier T x)
        intro B _
        change ENNReal.ofReal ((x+B T)/x) * φ (Fin.snoc (H (wienerPast s B)) (x+B T)) = _
        rw [hWhist]
        exact congrArg (fun u => ENNReal.ofReal ((x+B T)/x) * φ u) (snoc_castSucc_eq (wienerTuple x τ B))

end WP.Probability.Wiener
