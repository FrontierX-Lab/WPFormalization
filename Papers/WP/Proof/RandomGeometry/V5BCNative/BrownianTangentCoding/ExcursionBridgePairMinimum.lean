import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionBridgeContinuousResidual
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionBridgeMinimumFiber
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionRadialGaussian

/-! The radial minima of two separated intervals on the same original
three-coordinate bridge, with the later minimum on a fixed sign interval. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set WithLp Filter MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev wienerMeasure := standardWienerPathLaw.toMeasure

private def bridgeBlock (p q : ℝ≥0) (w : WienerPath) : C(Icc p q, ℝ) :=
  ⟨fun x => unitBridgeCoordinate x.val w, by unfold unitBridgeCoordinate; fun_prop⟩

private theorem measurable_bridgeBlock (p q : ℝ≥0) : Measurable (bridgeBlock p q) := by
  let _ : CompactSpace (Icc p q) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (unitBridgeCoordinate x.val)
  unfold unitBridgeCoordinate
  fun_prop

private def assembledCoordinates {V : Type} [MeasurableSpace V]
    (i : Fin 3) : (V × (Fin 2 → V)) ≃ᵐ (Fin 3 → V) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => V) i).symm

private theorem assembledCoordinates_apply_self {V : Type} [MeasurableSpace V]
    (i : Fin 3) (w : V) (rest : Fin 2 → V) :
    assembledCoordinates i (w, rest) i = w :=
  Fin.insertNth_apply_same (α := fun _ => V) i w rest

private theorem assembledCoordinates_apply_succAbove {V : Type} [MeasurableSpace V]
    (i : Fin 3) (w : V) (rest : Fin 2 → V) (j : Fin 2) :
    assembledCoordinates i (w, rest) (i.succAbove j) = rest j :=
  Fin.insertNth_apply_succAbove (α := fun _ => V) i w rest j

/-- The native coordinate bridges restricted to the given interval. -/
def originalBridgeBlock (B : RadialWienerCoordinates) (p q : ℝ≥0) :
    Fin 3 → C(Icc p q, ℝ) := fun i => bridgeBlock p q (B i)

theorem measurable_originalBridgeBlock (p q : ℝ≥0) :
    Measurable (fun B : RadialWienerCoordinates => originalBridgeBlock B p q) :=
  measurable_pi_iff.mpr fun _ => (measurable_bridgeBlock p q).comp (measurable_pi_apply _)

private theorem ae_no_minimum_coincidence_fixed_other
    (i : Fin 3) (rest : Fin 2 → WienerPath) (p q a b c d : ℝ≥0)
    (hpq : p ≤ q) (hqa : q ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ w ∂wienerMeasure,
      let B : RadialWienerCoordinates := assembledCoordinates i (w, rest)
      (∀ x : Icc b c, r ≤ σ * (originalBridgeBlock B b c i x)) →
        shiftedBridgeRadiusMin (originalBridgeBlock B b c) i 0 ≠
          shiftedBridgeRadiusMin (originalBridgeBlock B p q) i 0 := by
  let J₁ := Icc p q
  let J₂ := Icc b c
  let _ : Nonempty J₁ := ⟨⟨p, ⟨le_rfl, hpq⟩⟩⟩
  let _ : Nonempty J₂ := ⟨⟨b, ⟨le_rfl, hbc⟩⟩⟩
  let _ : CompactSpace J₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace J₂ := isCompact_iff_compactSpace.mp isCompact_Icc
  let T := Iic a ⊕ J₂
  let _ : CompactSpace (Iic a) := isCompact_iff_compactSpace.mp (by
    rw [show Iic a = Icc 0 a by ext t; simp [zero_le]]
    exact isCompact_Icc)
  let _ : CompactSpace T := inferInstance
  let ξ := flatBridgeInnovation a b c d
  let R := continuousFlatBridgeResidual a b c d
  let e₁ : C(J₁, T) :=
    ⟨fun x => .inl ⟨x.val, (mem_Iic.mpr (x.property.2.trans hqa))⟩, by fun_prop⟩
  let e₂ : C(J₂, T) := ⟨Sum.inr, continuous_inr⟩
  let F₁ (v : C(T, ℝ)) := assembledCoordinates i (v.comp e₁, fun j => bridgeBlock p q (rest j))
  let F₂ (v : C(T, ℝ)) := assembledCoordinates i (v.comp e₂, fun j => bridgeBlock b c (rest j))
  let D (v : C(T, ℝ)) := (shiftedBridgeRadiusMin (F₁ v) i 0, F₂ v)
  have hComp₁ : Measurable (fun v : C(T, ℝ) => v.comp e₁) :=
    ContinuousMap.measurable_iff_eval.mpr fun x => ContinuousMap.measurable_eval (e₁ x)
  have hComp₂ : Measurable (fun v : C(T, ℝ) => v.comp e₂) :=
    ContinuousMap.measurable_iff_eval.mpr fun x => ContinuousMap.measurable_eval (e₂ x)
  have hF₁ : Measurable F₁ :=
    (assembledCoordinates i).measurable.comp (hComp₁.prodMk measurable_const)
  have hF₂ : Measurable F₂ :=
    (assembledCoordinates i).measurable.comp (hComp₂.prodMk measurable_const)
  have hD : Measurable D :=
    ((measurable_shiftedBridgeRadiusMin i).comp (hF₁.prodMk measurable_const)).prodMk hF₂
  have hLaw := flatBridgeInnovation_hasLaw hab hbc hcd
  have hξ : Measurable ξ := by unfold ξ flatBridgeInnovation; fun_prop
  let _ : NullSingletonClass (wienerMeasure.map ξ) := by
    change NullSingletonClass (wienerMeasure.map (flatBridgeInnovation a b c d))
    rw [hLaw.map_eq]
    exact nullSingletonClass_gaussianReal (flatBridgeInnovationVariance_pos hab hcd).ne'
  have hR := measurable_continuousFlatBridgeResidual a b c d
  have hin := (flatBridgeInnovation_indep_continuousFlatBridgeResidual hab hbc hcd hd).comp
    measurable_id hD
  have h := ae_shiftedBridgeRadiusMin_ne_of_indep wienerMeasure ξ (D ∘ R)
    hξ (hD.comp hR) hin i σ hσ hr
  filter_upwards [h] with w hw
  let B : RadialWienerCoordinates := assembledCoordinates i (w, rest)
  have hFirst : F₁ (R w) = originalBridgeBlock B p q := by
    apply funext
    refine i.forall_iff_succAbove.mpr ⟨?_, ?_⟩
    · ext x
      change assembledCoordinates i ((R w).comp e₁, _) i x =
        bridgeBlock p q (assembledCoordinates i (w, rest) i) x
      rw [assembledCoordinates_apply_self, assembledCoordinates_apply_self]
      change unitBridgeCoordinate x.val w - 0 * ξ w = unitBridgeCoordinate x.val w
      ring
    · intro j
      change assembledCoordinates i ((R w).comp e₁, _) (i.succAbove j) =
        bridgeBlock p q (assembledCoordinates i (w, rest) (i.succAbove j))
      rw [assembledCoordinates_apply_succAbove, assembledCoordinates_apply_succAbove]
  have hSecond (x : J₂) : ∀ j : Fin 3,
      F₂ (R w) j x + (if j=i then ξ w else 0) = originalBridgeBlock B b c j x := by
    refine i.forall_iff_succAbove.mpr ⟨?_, ?_⟩
    · change assembledCoordinates i ((R w).comp e₂, _) i x + (if i=i then ξ w else 0) =
        bridgeBlock b c (assembledCoordinates i (w, rest) i) x
      rw [assembledCoordinates_apply_self, assembledCoordinates_apply_self]
      simp only [ite_true]
      change unitBridgeCoordinate x.val w - 1 * ξ w + ξ w = unitBridgeCoordinate x.val w
      ring
    · intro j
      change assembledCoordinates i ((R w).comp e₂, _) (i.succAbove j) x +
          (if i.succAbove j=i then ξ w else 0) =
        bridgeBlock b c (assembledCoordinates i (w, rest) (i.succAbove j)) x
      rw [assembledCoordinates_apply_succAbove, assembledCoordinates_apply_succAbove]
      simp only [Fin.succAbove_ne, ite_false, add_zero]
      rfl
  have hRadius : shiftedBridgeRadius (F₂ (R w)) i (ξ w) =
      shiftedBridgeRadius (originalBridgeBlock B b c) i 0 := by
    funext x
    unfold shiftedBridgeRadius
    congr 2
    funext j
    rw [hSecond]
    simp
  have hSecondMin : shiftedBridgeRadiusMin (F₂ (R w)) i (ξ w) =
      shiftedBridgeRadiusMin (originalBridgeBlock B b c) i 0 :=
    congrArg (fun K : J₂ → ℝ => sInf (range K)) hRadius
  dsimp only
  intro hSign
  have hSign' (x : J₂) : r ≤ σ * (F₂ (R w) i x + ξ w) := by
    rw [show F₂ (R w) i x + ξ w = originalBridgeBlock B b c i x by simpa using hSecond x i]
    exact hSign x
  have hNo := hw hSign'
  change shiftedBridgeRadiusMin (F₂ (R w)) i (ξ w) ≠
    shiftedBridgeRadiusMin (F₁ (R w)) i 0 at hNo
  simpa only [hFirst, hSecondMin] using hNo


/-- The two fixed intervals have distinct native radial minima almost surely
on every fixed positive or negative sign interval of the later coordinate. -/
theorem ae_original_bridge_minima_ne_of_sign
    (i : Fin 3) (p q a b c d : ℝ≥0)
    (hpq : p ≤ q) (hqa : q ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (r : ℝ) (hr : 0 < r) :
    ∀ᵐ B ∂radialWienerCoordinatesLaw,
      (∀ x : Icc b c, r ≤ σ * (originalBridgeBlock B b c i x)) →
        shiftedBridgeRadiusMin (originalBridgeBlock B b c) i 0 ≠
          shiftedBridgeRadiusMin (originalBridgeBlock B p q) i 0 := by
  let J₁ := Icc p q
  let J₂ := Icc b c
  let _ : CompactSpace J₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : CompactSpace J₂ := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : Nonempty J₁ := ⟨⟨p, ⟨le_rfl, hpq⟩⟩⟩
  let _ : Nonempty J₂ := ⟨⟨b, ⟨le_rfl, hbc⟩⟩⟩
  let m₁ (B : RadialWienerCoordinates) := shiftedBridgeRadiusMin (originalBridgeBlock B p q) i 0
  let m₂ (B : RadialWienerCoordinates) := shiftedBridgeRadiusMin (originalBridgeBlock B b c) i 0
  let P (B : RadialWienerCoordinates) := (∀ x : J₂, r ≤ σ * (originalBridgeBlock B b c i x)) →
    m₂ B ≠ m₁ B
  have h₁ : Measurable m₁ := by
    let F (z : (Fin 3 → C(J₁, ℝ)) × ℝ) := shiftedBridgeRadiusMin z.1 i z.2
    change Measurable (F ∘ fun B => (originalBridgeBlock B p q, 0))
    have hF : Measurable F := measurable_shiftedBridgeRadiusMin i
    exact hF.comp ((measurable_originalBridgeBlock p q).prodMk measurable_const)
  have h₂ : Measurable m₂ := by
    let F (z : (Fin 3 → C(J₂, ℝ)) × ℝ) := shiftedBridgeRadiusMin z.1 i z.2
    change Measurable (F ∘ fun B => (originalBridgeBlock B b c, 0))
    have hF : Measurable F := measurable_shiftedBridgeRadiusMin i
    exact hF.comp ((measurable_originalBridgeBlock b c).prodMk measurable_const)
  have hSign : MeasurableSet {B : RadialWienerCoordinates | ∀ x : J₂,
      r ≤ σ * originalBridgeBlock B b c i x} := by
    rw [show {B : RadialWienerCoordinates | ∀ x : J₂, r ≤ σ * originalBridgeBlock B b c i x} =
        ⋂ x : J₂, {B : RadialWienerCoordinates | r ≤ σ * originalBridgeBlock B b c i x} by
      ext w; simp]
    apply (isClosed_iInter fun x => ?_).measurableSet
    apply isClosed_le continuous_const
    change Continuous (fun B : RadialWienerCoordinates => σ * (B i x.val - (x.val : ℝ) * B i 1))
    fun_prop
  have hP : MeasurableSet {B | P B} := by
    rw [show {B | P B} = ({B : RadialWienerCoordinates | ∀ x : J₂,
        r ≤ σ * originalBridgeBlock B b c i x} ∩ {B | m₂ B = m₁ B})ᶜ by
      ext B
      simp [P]]
    exact (hSign.inter (measurableSet_eq_fun h₂ h₁)).compl
  let Z : (WienerPath × (Fin 2 → WienerPath)) ≃ᵐ RadialWienerCoordinates := assembledCoordinates i
  let ν := Measure.pi (fun _ : Fin 2 => wienerMeasure)
  have hZ : MeasurePreserving Z.symm radialWienerCoordinatesLaw (wienerMeasure.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => wienerMeasure) i
  have hQ : MeasurableSet {z | P (Z z)} := Z.measurable hP
  have hProd : ∀ᵐ z ∂wienerMeasure.prod ν, P (Z z) := by
    apply (Measure.ae_prod_iff_ae_ae hQ).mpr
    apply (Measure.ae_ae_comm hQ).mpr
    apply ae_of_all
    intro rest
    exact ae_no_minimum_coincidence_fixed_other i rest p q a b c d hpq hqa hab hbc hcd hd σ hσ r hr
  filter_upwards [hZ.quasiMeasurePreserving.ae hProd] with B hB
  have hB' : P (Z (Z.symm B)) := hB
  simpa only [MeasurableEquiv.apply_symm_apply] using hB'

end WP.V5.Brownian.TangentCoding
