import Papers.WP.Proof.Probability.OriginalWienerBridgeConditioning
import Mathlib.Topology.ContinuousMap.Compact

/-! Joint endpoint and compact residual laws on the three original Wiener
coordinates of the finite radial excursion. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

abbrev VectorBridgeCoordinates (T : ℝ≥0) := Fin 3 → C(Iic T, ℝ)

abbrev WienerTerminalCoordinates := Fin 3 → ℝ

private abbrev W := standardWienerPathLaw.toMeasure
private abbrev P := radialWienerCoordinatesLaw

theorem compact_wienerTime (T : ℝ≥0) : CompactSpace (Iic T) :=
  isCompact_iff_compactSpace.mp (by
    rw [show Iic T = Icc 0 T by ext t; simp [zero_le]]
    exact isCompact_Icc)

/-- The three actual Wiener terminal values before conditioning. -/
def wienerTerminalCoordinates (T : ℝ≥0) (B : RadialWienerCoordinates) :
    WienerTerminalCoordinates := fun i => B i T

theorem measurable_wienerTerminalCoordinates (T : ℝ≥0) :
    Measurable (wienerTerminalCoordinates T) :=
  measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)

/-- The three compact pinned residuals on the same original increment sample. -/
def wienerVectorBridge (T : ℝ≥0) (B : RadialWienerCoordinates) :
    VectorBridgeCoordinates T := fun i => wienerCompactBridge T (B i)

theorem measurable_wienerVectorBridge (T : ℝ≥0) : Measurable (wienerVectorBridge T) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerCompactBridge T).comp (measurable_pi_apply i)

/-- The terminal vector and the whole compact vector bridge on the same
three original Brownian coordinates are independent. -/
theorem original_wienerVectorBridge_joint_law (T : ℝ≥0) (hT : 0 < T) :
    P.map (fun B => (wienerTerminalCoordinates T B,wienerVectorBridge T B)) =
      (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).prod (P.map (wienerVectorBridge T)) := by
  let Q : Measure ℝ := gaussianReal 0 T
  let V := W.map (wienerCompactBridge T)
  let F (w : C(ℝ≥0,ℝ)) := (w T,wienerCompactBridge T w)
  have hF : Measurable F := (ContinuousMap.measurable_eval T).prodMk (measurable_wienerCompactBridge T)
  have hLaw : W.map F = Q.prod V := by
    simpa only [zero_add] using wienerTerminal_compactBridge_law T hT 0
  let A := MeasurableEquiv.arrowProdEquivProdArrow ℝ C(Iic T,ℝ) (Fin 3)
  let Fπ (B : RadialWienerCoordinates) (i : Fin 3) := F (B i)
  have hFπ : Measurable Fπ := measurable_pi_iff.mpr fun i => hF.comp (measurable_pi_apply i)
  have hMap : P.map Fπ = Measure.pi (fun _ : Fin 3 => Q.prod V) := by
    change ((Measure.pi fun _ : Fin 3 => W).map Fπ) = _
    rw [Measure.pi_map_pi (f := fun _ : Fin 3 => F) (fun _ => hF.aemeasurable), hLaw]
  let _ : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff
    (measurable_wienerCompactBridge T).aemeasurable).2 inferInstance
  have hArrange : (Measure.pi (fun _ : Fin 3 => Q.prod V)).map A =
      (Measure.pi (fun _ : Fin 3 => Q)).prod (Measure.pi (fun _ : Fin 3 => V)) :=
    (measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ : Fin 3 => Q)
      (fun _ : Fin 3 => V)).map_eq
  have hResidual : P.map (wienerVectorBridge T) = Measure.pi (fun _ : Fin 3 => V) := by
    change (Measure.pi fun _ : Fin 3 => W).map (fun B i => wienerCompactBridge T (B i)) = _
    rw [Measure.pi_map_pi (f := fun _ : Fin 3 => wienerCompactBridge T)
      (fun _ => (measurable_wienerCompactBridge T).aemeasurable)]
  change P.map (A ∘ Fπ) = _
  rw [← Measure.map_map A.measurable hFπ, hMap, hArrange, hResidual]

/-- Reconstruct the original compact radius from its terminal vector and
its centered vector bridge. -/
def reconstructWienerRadius (T : ℝ≥0)
    (p : WienerTerminalCoordinates × VectorBridgeCoordinates T) : C(Iic T,ℝ) :=
  ⟨fun t => ‖(toLp 2 (fun i : Fin 3 =>
    p.2 i t + ((t.val:ℝ)/(T:ℝ))*p.1 i) : EuclideanSpace ℝ (Fin 3))‖, by
    apply Continuous.norm
    apply (PiLp.continuous_toLp _ _).comp
    exact continuous_pi fun _ => by fun_prop⟩

theorem continuous_reconstructWienerRadius (T : ℝ≥0) :
    Continuous (reconstructWienerRadius T) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (WienerTerminalCoordinates × VectorBridgeCoordinates T) × Iic T =>
    ‖(toLp 2 (fun i : Fin 3 => p.1.2 i p.2 +
      ((p.2.val:ℝ)/(T:ℝ))*p.1.1 i) : EuclideanSpace ℝ (Fin 3))‖)
  apply Continuous.norm
  apply (PiLp.continuous_toLp _ _).comp
  exact continuous_pi fun i => by
    have hBridge : Continuous (fun p : (WienerTerminalCoordinates × VectorBridgeCoordinates T) × Iic T =>
        p.1.2 i p.2) :=
      continuous_eval.comp
        (((continuous_apply i).comp continuous_fst.snd).prodMk continuous_snd)
    exact hBridge.add (by fun_prop)

theorem measurable_reconstructWienerRadius (T : ℝ≥0) :
    Measurable (reconstructWienerRadius T) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : WienerTerminalCoordinates × VectorBridgeCoordinates T =>
    ‖(toLp 2 (fun i : Fin 3 => p.2 i t +
      ((t.val:ℝ)/(T:ℝ))*p.1 i) : EuclideanSpace ℝ (Fin 3))‖)
  apply Measurable.norm
  apply (PiLp.continuous_toLp _ _).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  exact ((ContinuousMap.measurable_eval t).comp ((measurable_pi_apply i).comp measurable_snd)).add
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))

/-- The literal unanchored compact radius of the three original Wiener paths. -/
def wienerCompactRadius (T : ℝ≥0) (B : RadialWienerCoordinates) : C(Iic T,ℝ) :=
  reconstructWienerRadius T (wienerTerminalCoordinates T B,wienerVectorBridge T B)

theorem wienerCompactRadius_apply (T : ℝ≥0) (B : RadialWienerCoordinates) (t : Iic T) :
    wienerCompactRadius T B t = ‖(toLp 2 (fun i : Fin 3 => B i t.val) :
      EuclideanSpace ℝ (Fin 3))‖ := by
  change ‖(toLp 2 (fun i : Fin 3 => (B i t.val - ((t.val:ℝ)/(T:ℝ))*B i T) +
      ((t.val:ℝ)/(T:ℝ))*B i T) : EuclideanSpace ℝ (Fin 3))‖ = _
  simp only [sub_add_cancel]

theorem measurable_wienerCompactRadius (T : ℝ≥0) : Measurable (wienerCompactRadius T) :=
  (measurable_reconstructWienerRadius T).comp
    ((measurable_wienerTerminalCoordinates T).prodMk (measurable_wienerVectorBridge T))

/-- The centered radius is exactly the vector bridge with terminal zero. -/
def wienerCompactPinnedRadius (T : ℝ≥0) (B : RadialWienerCoordinates) : C(Iic T,ℝ) :=
  reconstructWienerRadius T (0,wienerVectorBridge T B)

theorem wienerCompactPinnedRadius_apply (T : ℝ≥0) (B : RadialWienerCoordinates) (t : Iic T) :
    wienerCompactPinnedRadius T B t =
      ‖(toLp 2 (fun i : Fin 3 => B i t.val-((t.val:ℝ)/(T:ℝ))*B i T) :
        EuclideanSpace ℝ (Fin 3))‖ := by
  change ‖(toLp 2 (fun i : Fin 3 => (B i t.val-((t.val:ℝ)/(T:ℝ))*B i T) +
    ((t.val:ℝ)/(T:ℝ))*(0:ℝ)) : EuclideanSpace ℝ (Fin 3))‖ = _
  simp only [mul_zero, add_zero]

theorem measurable_wienerCompactPinnedRadius (T : ℝ≥0) :
    Measurable (wienerCompactPinnedRadius T) :=
  (measurable_reconstructWienerRadius T).comp
    (measurable_const.prodMk (measurable_wienerVectorBridge T))

/-- The radius anchored by the initial increment agrees with the
unanchored compact radius almost surely on the original Wiener source. -/
theorem ae_wienerCompactRadius_eq (T : ℝ≥0) :
    ∀ᵐ B ∂P, wienerCompactRadius T B = wienerPast T (radialWiener B) := by
  filter_upwards [ae_radialWiener_eq_norm] with B hB
  apply ContinuousMap.ext
  intro t
  rw [wienerCompactRadius_apply]
  exact (hB t.val).symm

/-- The compact law at unit duration is the actual normalized finite
radial excursion readout, with no change of its three Wiener inputs. -/
theorem original_wienerCompactPinnedRadius_unit_law :
    P.map (wienerCompactPinnedRadius 1) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map
        (fun e => e.comp ⟨fun t : Iic (1:ℝ≥0) => (t.val:ℝ), by fun_prop⟩) := by
  let R (e : C(ℝ,ℝ)) :=
    e.comp ⟨fun t : Iic (1:ℝ≥0) => (t.val:ℝ), by fun_prop⟩
  let _ : CompactSpace (Iic (1:ℝ≥0)) := compact_wienerTime 1
  have hR : Measurable R := ContinuousMap.measurable_iff_eval.mpr
    (fun t => ContinuousMap.measurable_eval (t.val:ℝ))
  have hLaw : normalizedExcursionRadialBridgeLaw.toMeasure = P.map excursionRadialBridge := rfl
  change P.map (wienerCompactPinnedRadius 1) = normalizedExcursionRadialBridgeLaw.toMeasure.map R
  rw [hLaw, Measure.map_map hR measurable_excursionRadialBridge]
  congr 1
  funext B
  apply ContinuousMap.ext
  intro t
  rw [wienerCompactPinnedRadius_apply]
  change _ = excursionRadialBridge B (t.val:ℝ)
  have ht : (t.val:ℝ) ∈ Icc (0:ℝ) 1 := ⟨t.val.prop, by exact_mod_cast t.property⟩
  rw [excursionRadialBridge_apply_of_mem B ht, Real.toNNReal_coe]
  simp

end WP.Probability.Wiener
