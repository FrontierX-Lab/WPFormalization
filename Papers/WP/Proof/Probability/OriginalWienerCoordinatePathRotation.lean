import Papers.WP.Proof.Probability.OriginalWienerVectorGridRotation
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Data.Finset.Sort

/-! Candidate to extend finite ordered vector isotropy to the complete
original product path, and hence to its literal compact bridge residual. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw
private abbrev J := Fin 3 × ℝ≥0

private def coordinateObservations (B : Ω) (p : J) : ℝ := B p.1 p.2

private theorem coordinateObservations_comap :
    MeasurableSpace.comap coordinateObservations inferInstance = (inferInstance : MeasurableSpace Ω) := by
  calc
    _ = ⨆ j : J, MeasurableSpace.comap (fun B : Ω => B j.1 j.2) inferInstance := by
      simp only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
      rfl
    _ = ⨆ i : Fin 3, ⨆ t : ℝ≥0, MeasurableSpace.comap (fun B : Ω => B i t) inferInstance :=
      iSup_prod
    _ = ⨆ i : Fin 3, MeasurableSpace.comap (fun B : Ω => B i)
        (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
      refine iSup_congr fun i => ?_
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.comap_iSup]
      exact iSup_congr fun t =>
        (MeasurableSpace.comap_comp (m := (inferInstance : MeasurableSpace ℝ))
          (f := fun w : C(ℝ≥0,ℝ) => w t) (g := fun B : Ω => B i)).symm
    _ = (inferInstance : MeasurableSpace Ω) := rfl

/-- The fixed-time Gaussian isotropy premise is proved as
`gaussianWienerVector_rotation_law` in the radial endpoint module. -/
theorem original_wienerCoordinatePaths_rotate_of_endpoints
    (e : R3 ≃ₗᵢ[ℝ] R3)
    (hIso : ∀ d : ℝ≥0,
      ((Measure.pi (fun _ : Fin 3 => gaussianReal 0 d)).map
        (toLp 2 : (Fin 3 → ℝ) → R3)).map e =
        (Measure.pi (fun _ : Fin 3 => gaussianReal 0 d)).map
          (toLp 2 : (Fin 3 → ℝ) → R3)) :
    P.map (rotateWienerCoordinatePaths e) = P := by
  classical
  let R := rotateWienerCoordinatePaths (K := ℝ≥0) e
  have hR : Measurable R := measurable_rotateWienerCoordinatePaths e
  let C : Set (Set Ω) := preimage coordinateObservations '' measurableCylinders (fun _ : J => ℝ)
  have hGen : (inferInstance : MeasurableSpace Ω) = MeasurableSpace.generateFrom C := by
    rw [show C = preimage coordinateObservations '' measurableCylinders (fun _ : J => ℝ) from rfl,
      ← MeasurableSpace.comap_generateFrom,generateFrom_measurableCylinders,coordinateObservations_comap]
  refine ext_of_generate_finite C hGen (isPiSystem_measurableCylinders.comap coordinateObservations) ?_ ?_
  · rintro s ⟨s',hs',rfl⟩
    obtain ⟨I,U,hU,rfl⟩ := (mem_measurableCylinders s').mp hs'
    let Q (B : Ω) (i : I) : ℝ := coordinateObservations B i.val
    have hQ : Measurable Q := measurable_pi_iff.mpr fun i =>
      (ContinuousMap.measurable_eval i.val.2).comp (measurable_pi_apply i.val.1)
    let S : Finset ℝ≥0 := insert 0 (I.image Prod.snd)
    have h0 : (0:ℝ≥0) ∈ S := Finset.mem_insert_self _ _
    have hPos : 0 < S.card := Finset.card_pos.mpr ⟨0,h0⟩
    let n := S.card-1
    have hCard : S.card = n+1 := by dsimp [n]; omega
    let E := S.orderIsoOfFin hCard
    let τ := S.orderEmbOfFin hCard
    have hτ0 : τ 0 = 0 := by
      apply le_antisymm _ zero_le
      let i := E.symm ⟨0,h0⟩
      have hi : τ i = 0 := congrArg Subtype.val (E.apply_symm_apply ⟨0,h0⟩)
      exact (τ.monotone (Fin.zero_le i)).trans_eq hi
    let idx (i : I) : S := ⟨i.val.2,Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩)⟩
    let X (B : Ω) (i : Fin (n+1)) : R3 := toLp 2 (fun j => B j (τ i))
    let G (v : Fin (n+1) → R3) (i : I) : ℝ :=
      (EuclideanSpace.proj i.val.1) (v (E.symm (idx i)))
    have hX : Measurable X := measurable_pi_iff.mpr fun i =>
      (PiLp.continuous_toLp _ _).measurable.comp
        (measurable_pi_iff.mpr fun j => (ContinuousMap.measurable_eval (τ i)).comp (measurable_pi_apply j))
    have hG : Measurable G := measurable_pi_iff.mpr fun i =>
      (EuclideanSpace.proj i.val.1).continuous.measurable.comp (measurable_pi_apply (E.symm (idx i)))
    have hQX : Q = G ∘ X := by
      funext B i
      have hi : τ (E.symm (idx i)) = i.val.2 :=
        congrArg Subtype.val (E.apply_symm_apply (idx i))
      change B i.val.1 i.val.2 = B i.val.1 (τ (E.symm (idx i)))
      rw [hi]
    have hGrid := original_wienerVectorGrid_rotation_of_endpoints τ τ.monotone hτ0 e hIso
    change P.map (X ∘ R) = P.map X at hGrid
    have hQlaw : P.map (Q ∘ R) = P.map Q := by
      rw [hQX]
      change P.map (G ∘ (X ∘ R)) = P.map (G ∘ X)
      rw [← Measure.map_map hG (hX.comp hR),hGrid,Measure.map_map hG hX]
    change (P.map R) (Q ⁻¹' U) = P (Q ⁻¹' U)
    calc
      _ = ((P.map R).map Q) U := (Measure.map_apply hQ hU).symm
      _ = (P.map Q) U := by rw [Measure.map_map hQ hR,hQlaw]
      _ = _ := Measure.map_apply hQ hU
  · simp


/-- The original full three-coordinate Wiener path law is invariant
under the same spatial rotation at every time. -/
theorem original_wienerCoordinatePaths_rotate (e : R3 ≃ₗᵢ[ℝ] R3) :
    P.map (rotateWienerCoordinatePaths e) = P :=
  original_wienerCoordinatePaths_rotate_of_endpoints e
    (fun d => gaussianWienerVector_rotation_law d e)

/-- The entire centered residual of the original vector bridge is
spatially isotropic on its literal compact time interval. -/
theorem original_wienerVectorBridge_rotation (T : ℝ≥0) (e : R3 ≃ₗᵢ[ℝ] R3) :
    (P.map (wienerVectorBridge T)).map (rotateWienerCoordinatePaths e) =
      P.map (wienerVectorBridge T) :=
  original_wienerVectorBridge_rotation_of_wiener_rotation T e
    (original_wienerCoordinatePaths_rotate e)

/-- The conditional law of the whole radial window depends only on
the norm of the actual terminal vector. -/
theorem wienerRadialWindowGivenVector_eq_of_norm_eq (T : ℝ≥0) (v w : R3)
    (hn : ‖v‖ = ‖w‖) :
    wienerRadialWindowGivenVector T v = wienerRadialWindowGivenVector T w := by
  by_cases hv : v = 0
  · have hw : w = 0 := norm_eq_zero.mp (hn.symm.trans (by rw [hv,norm_zero]))
    rw [hv,hw]
  · have hw : w ≠ 0 := norm_pos_iff.mp (hn ▸ norm_pos_iff.mpr hv)
    obtain ⟨e,he⟩ := exists_originalWienerVector_axis_alignment v hv
    obtain ⟨f,hf⟩ := exists_originalWienerVector_axis_alignment w hw
    let Q := e.trans f.symm
    have hQ : Q v = w := by
      change f.symm (e v) = w
      rw [he,hn,← hf,f.symm_apply_apply]
    have h := wienerRadialWindowGivenVector_rotate T Q v (original_wienerVectorBridge_rotation T Q)
    rw [hQ] at h
    exact h.symm

end WP.Probability.Wiener
