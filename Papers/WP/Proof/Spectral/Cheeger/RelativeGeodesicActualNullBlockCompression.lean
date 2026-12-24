import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualInitialNullBlocks
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPeriodicPlacement

/-! The actual initial null blocks feed the original terminal
compression with the same lifted loop parameter at each endpoint. -/

noncomputable section
set_option autoImplicit false

open Filter Function Metric Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

local notation "π" => OrbitSurface.projection Γ

/-- Extend the actual closed original lift periodically while preserving
its written parameter over the unit interval. -/
theorem exists_smooth_periodic_extension_of_closed_lift
    (f : ClosedLoop (Space Γ C)) (hSmooth : smoothClosedLoop Γ C f)
    (L : ClosedLoop ℍ) (hL : ∀ t, π (L.map t) = (f.map t).val) :
    ∃ q : ℝ → ℍ, ContDiff ℝ ∞ (fun s => (q s : ℂ)) ∧
      Function.Periodic q 1 ∧ ∀ s : unitInterval, q s.val = L.map s := by
  obtain ⟨v, γ, hv, hProj, hDeck⟩ := smoothClosedLoop_exists_smooth_deck_lift Γ f hSmooth
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Γ (v 0) (L.map 0)).mp
    ((hProj 0).trans (hL 0).symm)
  let q (s : ℝ) := δ • v s
  have hq : ContDiff ℝ ∞ (fun s => (q s : ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun s => contDiffAt_moebius_curve (δ : SL(2, ℝ)) hv.contDiffAt
  have hqCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hEq : (fun t : unitInterval => q t.val) = L.map :=
    (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (hqCont.comp continuous_subtype_val) L.map.continuous
      (funext fun t => (OrbitSurface.projection_smul Γ δ (v t.val)).trans
        ((hProj t).trans (hL t).symm)) 0 hδ
  have hEnd : v 1 = v 0 := by
    apply (MulAction.injective δ)
    change q 1 = q 0
    exact (congrFun hEq 1).trans (L.closed.symm.trans (congrFun hEq 0).symm)
  have hγ : γ = 1 := IsCancelSMul.eq_one_of_smul
    ((by simpa only [zero_add] using (hDeck 0).symm : γ • v 0 = v 1).trans hEnd)
  refine ⟨q, hq, ?_, congrFun hEq⟩
  intro s
  change δ • v (s + 1) = δ • v s
  rw [hDeck, hγ, one_smul]

/-- The actual null block can supply all its componentwise terminal
traces, in the identity frame and with the identity deck transformation. -/
theorem exists_actual_null_block_terminal_compression {n : ℕ}
    (f : Fin n → ClosedLoop (Space Γ C)) (hSmooth : ∀ i, smoothClosedLoop Γ C (f i))
    (A : CompactCutIsotopy Γ C) (L : Fin n → ClosedLoop ℍ)
    (hOriginal : ∀ i s, π ((L i).map s) = ((f i).map s).val)
    (center : ℍ) (radius chartRadius : ℝ) (hRadius : 0 < radius)
    (hChartRadius : radius < chartRadius) (hHeight : radius < center.im)
    (hChart : InjOn π ((↑) ⁻¹' ball (center : ℂ) chartRadius : Set ℍ))
    (hInside : π '' ((↑) ⁻¹' ball (center : ℂ) chartRadius : Set ℍ) ⊆ interior (imageDomain Γ C))
    (hDisk : ∀ i s, (A.coverLift (1, (L i).map s) : ℂ) ∈ ball (center : ℂ) radius)
    (u : ℕ → Icc (0 : ℝ) 1) (hFirst : (u 0).val = 1) (hPositive : ∀ k, 0 < (u k).val)
    (hAnti : Antitone fun k => (u k).val) (hZero : Tendsto (fun k => (u k).val) atTop (𝓝 0)) :
    let region (k : ℕ) := π '' ((↑) ⁻¹' closedBall (center : ℂ) ((u k).val * radius) : Set ℍ)
    ∃ (localMotion : ℕ → CompactCutIsotopy Γ C) (trace : Fin n → StraighteningTrace)
      (terminal : ℕ → Fin n → LiftedCurve),
      (∀ k, IsClosed (region k)) ∧ Antitone region ∧ (⋂ k, region k) = {π center} ∧
      (∀ k t x, x ∉ region k → (localMotion k).map t x = x) ∧
      (∀ i r s, (trace i).coordinatePoint r s =
        (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement)) ∧
      (∀ i (t : unitInterval), (trace i).initialPoint t.val = (L i).map t) ∧
      (∀ k i, (trace i).IsTerminalCurve k (terminal k i)) ∧
      (∀ i (t : unitInterval), A.coverLift (1, (trace i).initialPoint t.val) =
        (trace i).curvePoint (terminal 0 i) t.val) ∧
      (∀ k i (t : unitInterval), (localMotion k).coverLift (1, (trace i).curvePoint (terminal k i) t.val) =
        (trace i).curvePoint (terminal (k + 1) i) t.val) ∧
      ∀ k i (t : unitInterval), π ((trace i).curvePoint (terminal k i) t.val) ∈ region k := by
  classical
  choose q hq hPeriod hParam using fun i =>
    exists_smooth_periodic_extension_of_closed_lift (f i) (hSmooth i) (L i) (hOriginal i)
  let p (i : Fin n) (s : ℝ) := A.coverLift (1, q i s)
  have hp (i : Fin n) : ContDiff ℝ ∞ (fun s => (p i s : ℂ)) := A.smooth_endpoint_coverLift _ (hq i)
  have hpPer (i : Fin n) : Function.Periodic (p i) 1 :=
    fun s => congrArg (fun y => A.coverLift (1, y)) (hPeriod i s)
  let Q (i : Fin n) : C(ℝ, ℍ) := ⟨p i, UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (hp i).continuous⟩
  have hQDisk (i : Fin n) (s : ℝ) : (Q i s : ℂ) ∈ ball (center : ℂ) radius := by
    let t : unitInterval := ⟨Int.fract s, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hFract : p i t.val = p i s := by
      simpa only [t, Int.fract, mul_one] using (hpPer i).sub_int_mul_eq (⌊s⌋) (x := s)
    have hAt : Q i s = A.coverLift (1, (L i).map t) := by
      change p i s = _
      rw [← hFract]
      change A.coverLift (1, q i t.val) = _
      rw [hParam]
    rw [hAt]
    exact hDisk i t
  obtain ⟨R, B, hR, hClosed, hAntiRegion, hLim, hRegion, hFixed, hStep⟩ :=
    exists_ambient_disk_compression_sequence_explicit Γ (C := C) center radius chartRadius
      hRadius hChartRadius hHeight hChart hInside u hPositive hAnti hZero Q hpPer hQDisk
  let unity : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hq₁ (i : Fin n) : ContDiff ℝ 1 (fun s => (q i s : ℂ)) := (hq i).of_le (by simp)
  have hp₁ (i : Fin n) : ContDiff ℝ 1 (fun s => (p i s : ℂ)) := (hp i).of_le (by simp)
  have hqEnd (i : Fin n) : q i 0 = q i 1 := by simpa only [zero_add] using (hPeriod i 0).symm
  have hpEnd (i : Fin n) : p i 0 = p i 1 := by simpa only [zero_add] using (hpPer i 0).symm
  let initial (i : Fin n) := diskShrinkCurve center (q i) (hq₁ i) (hqEnd i) unity
  let terminal (k : ℕ) (i : Fin n) := diskShrinkCurve center (p i) (hp₁ i) (hpEnd i) (u k)
  have hInitialClosed (i : Fin n) : (initial i).displacement = 0 :=
    diskShrinkCurve_displacement center (q i) (hq₁ i) (hqEnd i) unity
  let trace (i : Fin n) := StraighteningTrace.of_disk_compression (initial i) (hInitialClosed i)
    center (p i) (hp₁ i) (hpEnd i) u hZero
  have hInit (i : Fin n) (s : ℝ) : (trace i).initialPoint s = q i s := by
    apply UpperHalfPlane.ext
    change (logHeightPoint ((initial i).radial s) ((initial i).longitudinal s) : ℂ) = (q i s : ℂ)
    rw [show ((logHeightPoint ((initial i).radial s) ((initial i).longitudinal s) : ℍ) : ℂ) =
      (center : ℂ) + ((unity.val : ℝ) : ℂ) * ((q i s : ℂ) - center)
      from diskShrinkCurve_point center (q i) (hq₁ i) (hqEnd i) unity s]
    simp [unity, add_sub_cancel]
  have hTerm (k : ℕ) (i : Fin n) (s : ℝ) : (trace i).curvePoint (terminal k i) s = R k i s := by
    apply UpperHalfPlane.ext
    change ((logHeightPoint ((terminal k i).radial s) ((terminal k i).longitudinal s) : ℍ) : ℂ) = _
    exact (diskShrinkCurve_point center (p i) (hp₁ i) (hpEnd i) (u k) s).trans (hR k i s).symm
  refine ⟨B, trace, terminal, hClosed, hAntiRegion, hLim, hFixed, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i r s
    change logHeightPoint r s = logHeightPoint r (s + (initial i).displacement)
    rw [hInitialClosed, add_zero]
  · intro i t
    exact (hInit i t.val).trans (hParam i t)
  · intro i t
    rw [hInit, hTerm]
    apply UpperHalfPlane.ext
    change (p i t.val : ℂ) = (R 0 i t.val : ℂ)
    rw [hR, hFirst]
    simp [Q, add_sub_cancel]
  · intro k i t
    rw [hTerm, hTerm]
    exact hStep k i t.val
  · intro k i t
    rw [hTerm]
    exact hRegion k i t.val

end WP.Spectral.RelativeGeodesic
