import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenModelTailReality
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPartitionPoleMass
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeGreenAbelHolomorphicDiagonal
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalGreenPartitionTrace

/-! The reduced compact and end traces, with their genuine model and free
identity corrections, give the locally defined original relative trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory WP.V5.Spectral.ModelZeta WP.V5.Stage1.GoodPantsLowerCount
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving.Next
open scoped BigOperators NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

local instance (a : ℝ≥0) : DiscreteTopology (sourceGroup a) :=
  literalNormalSourceFamily.discrete a
local instance (a : ℝ≥0) : IsCancelSMul (sourceGroup a) ℍ := literalNormalSourceFamily.free a

/-- The analytic free identity term is the common continuous zero-radius
value of the exact initial Green difference profile. -/
theorem continuousOn_original_initial_green_abel_profile (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    ContinuousOn (originalInitialGreenDifferenceProfile r w
      (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))) (Ici 0) := by
  obtain ⟨c,hc⟩ := free_green_difference_continuous_diagonal r w hr hw
  have he := freeGreenAbelHolomorphicDiagonal_eq_actual_initial r w hr hw c hc
  rw [he]
  exact hc

set_option maxHeartbeats 800000 in
-- The measured geometric expression and the original low pole use the same surface.
/-- On the real initial ray, the genuine whole diagonal minus its localized
end diagonals gives the reduced compact and end traces plus one resolvent pole.
Removing the original complete-model and free-identity terms then gives the
regularized logarithmic trace with the same fixed reference. -/
theorem original_physical_reduced_relative_green_initial
    (F : NormalSourceFamily) (s : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    {ι : Type*} [Fintype ι] (core : OrbitSurface (sourceGroup s) → ℝ)
    (endDiagonal : ι → ℍ → ℂ) (complement : ι → ℝ)
    (C E : ℂ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (W V : ℝ → ℝ)
    (hGeom : OriginalPhysicalGreenInitialTraceReadout F s r w
      (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)) core endDiagonal complement)
    (hTail : (∑ j, complement j) =
      (physicalTotalCyclicGreenTail s A B W V (r : ℂ) -
        physicalTotalCyclicGreenTail s A B W V (w : ℂ)).re)
    (hTrace :
      let Γ := sourceGroup s
      let P := originalInitialGreenDifferenceProfile r w
        (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
      (∫ x in OrbitSurface.fundamentalDomain Γ,
        orbitRegularizedGreenDifferenceKernel Γ P (OrbitSurface.projection Γ x)
          (OrbitSurface.projection Γ x) - ∑ j, endDiagonal j x) =
        C + E + (((modelEnergy s.val : ℂ) - (r : ℂ) * (1 - (r : ℂ)))⁻¹ -
          ((modelEnergy s.val : ℂ) - (w : ℂ) * (1 - (w : ℂ)))⁻¹)) :
    C + E - (physicalTotalCyclicGreenTail s A B W V (r : ℂ) -
        physicalTotalCyclicGreenTail s A B W V (w : ℂ)) -
      freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ) *
        ((∫ x in OrbitSurface.fundamentalDomain (sourceGroup s),
          (core (OrbitSurface.projection (sourceGroup s) x)) ^ 2 : ℝ) : ℂ) =
    actualInitialGreenRegularLogTrace F s r / (2 * (r : ℂ) - 1) -
      actualInitialGreenRegularLogTrace F s w / (2 * (w : ℂ) - 1) := by
  have hr' : (1 / 2 : ℝ) < (r : ℂ).re := by simpa using (show (1 / 2 : ℝ) < r by linarith)
  have hw' : (1 / 2 : ℝ) < (w : ℂ).re := by simpa using (show (1 / 2 : ℝ) < w by linarith)
  have h := hGeom.2
  dsimp only at h
  rw [hTrace,hTail,physical_total_cyclic_green_initial_difference_ofReal s A B hA hB W V r w hr hw,
    actual_full_small_normalized_logDeriv_eq_pole F s (r : ℂ) hr',
    actual_full_small_normalized_logDeriv_eq_pole F s (w : ℂ) hw'] at h
  convert h using 1
  ring

set_option maxHeartbeats 1200000 in
-- The finite types of actual cusp labels can depend on the waist.
/-- On a waist window, the original reduced physical traces and their
measured real readouts give a holomorphic and jointly continuous relative
regular trace in the exact original normalization. -/
theorem exists_local_original_physical_relative_regular_trace
    (F : NormalSourceFamily) (w : ℝ) (hw : 1 < w) (U : Set ℝ≥0)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (W V : ℝ → ℝ)
    (hWC : Continuous W) (hVC : Continuous V)
    (hWB : ∀ x, ‖W x‖ ≤ 1) (hVB : ∀ x, ‖V x‖ ≤ 1)
    (core : ∀ s : U, OrbitSurface (sourceGroup s.val) → ℝ)
    (hCoreArea : Continuous (fun s : U => ∫ x in
      OrbitSurface.fundamentalDomain (sourceGroup s.val),
      (core s (OrbitSurface.projection (sourceGroup s.val) x)) ^ 2))
    (C E : U → ℂ → ℂ)
    (hCA : ∀ s, AnalyticOnNhd ℂ (C s) (rightHalfPlane (1 / 2)))
    (hEA : ∀ s, AnalyticOnNhd ℂ (E s) (rightHalfPlane (1 / 2)))
    (hCC : Continuous (fun p : U × rightHalfPlane (1 / 2) => C p.1 p.2.val))
    (hEC : Continuous (fun p : U × rightHalfPlane (1 / 2) => E p.1 p.2.val))
    (hInitial : ∀ (s : U) (r : ℝ), 1 < r →
      ∃ (ι : Type) (card : Fintype ι) (endDiagonal : ι → ℍ → ℂ)
        (complement : ι → ℝ),
        letI := card
        let Γ := sourceGroup s.val
        let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
        let P := originalInitialGreenDifferenceProfile r w c
        OriginalPhysicalGreenInitialTraceReadout F s.val r w c (core s) endDiagonal complement ∧
        (∑ j, complement j) = (physicalTotalCyclicGreenTail s.val A B W V (r : ℂ) -
          physicalTotalCyclicGreenTail s.val A B W V (w : ℂ)).re ∧
        (∫ x in OrbitSurface.fundamentalDomain Γ,
          orbitRegularizedGreenDifferenceKernel Γ P (OrbitSurface.projection Γ x)
            (OrbitSurface.projection Γ x) - ∑ j, endDiagonal j x) =
          C s (r : ℂ) + E s (r : ℂ) +
            (((modelEnergy s.val.val : ℂ) - (r : ℂ) * (1 - (r : ℂ)))⁻¹ -
              ((modelEnergy s.val.val : ℂ) - (w : ℂ) * (1 - (w : ℂ)))⁻¹)) :
    ∃ (R : U → ℂ → ℂ),
      (∀ s, AnalyticOnNhd ℂ (R s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : U × rightHalfPlane (1 / 2) => R p.1 p.2.val) ∧
      ∀ (s : U) (r : ℝ), 1 < r → R s (r : ℂ) =
        actualInitialGreenRegularLogTrace F s.val r / (2 * (r : ℂ) - 1) -
          actualInitialGreenRegularLogTrace F s.val w / (2 * (w : ℂ) - 1) := by
  have hw' : (1 / 2 : ℝ) < (w : ℂ).re := by simpa using (show (1 / 2 : ℝ) < w by linarith)
  let S := rightHalfPlane (1 / 2)
  let Q := fun s : U => ∫ x in OrbitSurface.fundamentalDomain (sourceGroup s.val),
    (core s (OrbitSurface.projection (sourceGroup s.val) x)) ^ 2
  let D := freeGreenAbelHolomorphicDiagonal (w : ℂ)
  let M := fun s : U => physicalTotalCyclicGreenTail s.val A B W V
  let R (s : U) (z : ℂ) := C s z + E s z - (M s z - M s (w : ℂ)) - D z * (Q s : ℂ)
  obtain ⟨hMA,hMC⟩ :=
    physical_total_cyclic_green_tail_joint_analytic A B hA hB W V hWC hVC hWB hVB
  have hDA := freeGreenAbelHolomorphicDiagonal_analytic (w : ℂ) hw'.le
  refine ⟨R, ?_, ?_, ?_⟩
  · intro s z hz
    exact (((hCA s z hz).add (hEA s z hz)).sub ((hMA s.val z hz).sub analyticAt_const)).sub
      ((hDA z hz).mul analyticAt_const)
  · let T : Set (ℝ≥0 × ℂ) := {p | 1 / 2 < p.2.re}
    have hFst : Continuous (fun p : U × S => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hSnd : Continuous (fun p : U × S => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hPair : Continuous (fun p : U × S => (p.1.val,p.2.val)) := hFst.prodMk hSnd
    have hRef : Continuous (fun p : U × S => (p.1.val,(w : ℂ))) :=
      hFst.prodMk continuous_const
    have hIn (p : U × S) : (1 / 2 : ℝ) < p.2.val.re := p.2.property
    let f (p : U × S) : T := ⟨(p.1.val,p.2.val),hIn p⟩
    let g (p : U × S) : T := ⟨(p.1.val,(w : ℂ)),hw'⟩
    have hf : Continuous f := hPair.subtype_mk (fun p => hIn p)
    have hg : Continuous g := hRef.subtype_mk (fun _ => hw')
    let MT (p : T) := physicalTotalCyclicGreenTail p.val.1 A B W V p.val.2
    have hMT : Continuous MT := hMC.domRestrict
    have hMC₁ := hMT.comp hf
    change Continuous (fun p : U × S => M p.1 p.2.val) at hMC₁
    have hMC₂ := hMT.comp hg
    change Continuous (fun p : U × S => M p.1 (w : ℂ)) at hMC₂
    have hDC : Continuous (fun p : U × S => D p.2.val) :=
      (show Continuous (fun z : S => D z.val) from hDA.continuousOn.domRestrict).comp continuous_snd
    have hQC : Continuous (fun p : U × S => (Q p.1 : ℂ)) :=
      Complex.continuous_ofReal.comp (hCoreArea.comp continuous_fst)
    exact ((hCC.add hEC).sub (hMC₁.sub hMC₂)).sub (hDC.mul hQC)
  · intro s r hr
    obtain ⟨ι,hι,endDiagonal,complement,hGeom,hTail,hTrace⟩ := hInitial s r hr
    let _ := hι
    exact original_physical_reduced_relative_green_initial F s.val r w hr hw (core s)
      endDiagonal complement (C s (r : ℂ)) (E s (r : ℂ)) A B hA hB W V hGeom hTail hTrace

end WP.V5.Spectral.SchulzeExact
