import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspMotion
import Papers.WP.Proof.Geometry.ActualClosedCuspTails

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped MatrixGroups UpperHalfPlane Topology
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "depth" => finiteCutCuspDepth Δ F z hz / 2

private theorem ambientCuspUpper_eq_logHeightPoint (h s : ℝ) :
    ambientCuspUpper 0 (-h, s) = logHeightPoint h s := by
  apply UpperHalfPlane.ext
  change (⟨s, Real.exp (0 - -h)⟩ : ℂ) = ⟨s, Real.exp h⟩
  rw [zero_sub, neg_neg]

/-- The already aligned horocycles in one actual cusp determine successive
compatible lifted motions and a decreasing sequence of closed supports.
Their intersection on the original orbit surface is empty. -/
theorem finiteCut_cusp_horocycle_compression_sequence
    (c : ParabolicCuspClass Γ) (e : ℕ → ℝ)
    (he : ∀ k, 0 < e k ∧ e k ≤ depth)
    (hAnti : Antitone e) (hZero : Tendsto e atTop (𝓝 0))
    {n : ℕ} (height phase orient : Fin n → ℝ)
    (hDistinct : Function.Injective height)
    (hFirst : ∀ i, cuspCutHeight (cuspClassShift Γ c) (e 0) < height i)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1) :
    let cut (k : ℕ) := cuspCutHeight (cuspClassShift Γ c) (e k)
    let terminalHeight (k : ℕ) (i : Fin n) := height i + cut k - cut 0
    let region (k : ℕ) := closure (cuspClassRegionAt Γ (e k) c)
    let point (k : ℕ) (i : Fin n) (s : ℝ) := cuspClassFrame Γ c •
      logHeightPoint (terminalHeight k i) (cuspClassShift Γ c * (phase i + orient i * s))
    ∃ A : ℕ → CompactCutIsotopy Γ C,
      (∀ i, Tendsto (fun k => terminalHeight k i) atTop atTop) ∧
      (∀ k, IsClosed (region k)) ∧ Antitone region ∧ (⋂ k, region k) = ∅ ∧
      (∀ k i s, OrbitSurface.projection Γ (point k i s) ∈ region k) ∧
      (∀ k t x, x ∉ region k → (A k).map t x = x) ∧
      (∀ k i s, (A k).coverLift (1, point k i s) = point (k + 1) i s) := by
  classical
  let γ := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  let hForm := cuspClassFrame_form Γ c
  have hq : q ≠ 0 := cuspClassShift_ne_zero Γ c
  let cut (k : ℕ) := cuspCutHeight q (e k)
  let terminalHeight (k : ℕ) (i : Fin n) := height i + cut k - cut 0
  let region (k : ℕ) := closure (cuspClassRegionAt Γ (e k) c)
  let phaseAt (i : Fin n) (s : ℝ) := q * (phase i + orient i * s)
  let point (k : ℕ) (i : Fin n) (s : ℝ) := P • logHeightPoint (terminalHeight k i) (phaseAt i s)
  have hCutMono : Monotone cut := by
    intro a b hab
    rcases lt_or_eq_of_le (hAnti hab) with hlt | hEq
    · exact (cuspCutHeight_strictAnti q hq (he b).1 hlt).le
    · simpa only [cut, hEq] using (le_refl (cuspCutHeight q (e a)))
  have hSmall (k : ℕ) : e k < 1 / 4 := by
    have hDepth := finiteCutCuspDepth_lt_quarter Δ F z hz
    linarith only [(he k).2, hDepth]
  have hHigh (k : ℕ) (i : Fin n) : cut k < terminalHeight k i := by
    have hi : cut 0 < height i := hFirst i
    dsimp only [terminalHeight]
    linarith only [hi]
  have hDenZero : Tendsto (fun k => 2 * Real.sinh (e k)) atTop (𝓝 0) := by
    have hC : Continuous (fun r : ℝ => 2 * Real.sinh r) := by fun_prop
    simpa only [Function.comp_def, Real.sinh_zero, mul_zero] using
      (hC.continuousAt (x := (0 : ℝ))).tendsto.comp hZero
  have hCutTop : Tendsto cut atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have hb : 0 < |q| / Real.exp b := div_pos (abs_pos.mpr hq) (Real.exp_pos b)
    filter_upwards [hDenZero.eventually (Iio_mem_nhds hb)] with k hk
    have hk' : 2 * Real.sinh (e k) < |q| / Real.exp b := mem_Iio.mp hk
    have hPos : 0 < 2 * Real.sinh (e k) :=
      mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (he k).1)
    change b ≤ Real.log (|q| / (2 * Real.sinh (e k)))
    apply (Real.le_log_iff_exp_le (div_pos (abs_pos.mpr hq) hPos)).mpr
    apply (le_div_iff₀ hPos).mpr
    simpa only [mul_comm] using ((lt_div_iff₀ (Real.exp_pos b)).mp hk').le
  have hHeightTop (i : Fin n) : Tendsto (fun k => terminalHeight k i) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_atTop.1 hCutTop) (b - height i + cut 0)] with k hk
    dsimp only [terminalHeight]
    linarith only [hk]
  have hRegionAnti : Antitone region := by
    intro a b hab
    apply closure_mono
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    rintro y ⟨w, hw, rfl⟩
    exact ⟨w, hw.trans_le (mul_le_mul_of_nonneg_left (hAnti hab) (by norm_num)), rfl⟩
  have hRegionLimit : (⋂ k, region k) = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    intro y hy
    let B (k : ℕ) := AddCircle q × Ici (cut k)
    have hRange (k : ℕ) :
        range (actualClosedTail Γ γ.val P q hForm (e k)) = region k := by
      change _ = closure (cuspClassRegionAt Γ (e k) c)
      rw [cuspClassRegionAt_representative]
      exact range_actualClosedTail Γ γ.val P q hForm hq (e k) (he k).1
    have hMember (k : ℕ) :
        ∃ p : B k, actualClosedTail Γ γ.val P q hForm (e k) p = y := by
      change y ∈ range (actualClosedTail Γ γ.val P q hForm (e k))
      rw [hRange]
      exact mem_iInter.mp hy k
    choose p hp using hMember
    let Z := AddCircle q × Ioi (cuspCutHeight q (1 / 4))
    let j : C(Z, OrbitSurface Γ) := actualOpenCuspCylinder Γ γ.val P q hForm (1 / 4)
    have hJ : IsOpenEmbedding j :=
      actualOpenCuspCylinder_isOpenEmbedding Γ γ.val γ.property P q hForm hq
        (1 / 4) (by norm_num) le_rfl
    let into (k : ℕ) (v : B k) : Z :=
      (v.1, ⟨v.2.val, (cuspCutHeight_strictAnti q hq (he k).1 (hSmall k)).trans_le
        (Set.mem_Ici.mp v.2.property)⟩)
    have hIn (k : ℕ) : j (into k (p k)) = y := hp k
    have hSameHeight (k : ℕ) : (p k).2.val = (p 0).2.val :=
      congrArg (fun v : Z => v.2.val) (hJ.injective ((hIn k).trans (hIn 0).symm))
    obtain ⟨k, hk⟩ := ((tendsto_atTop.1 hCutTop) ((p 0).2.val + 1)).exists
    have hCutLe : cut k ≤ (p k).2.val := Set.mem_Ici.mp (p k).2.property
    linarith only [hk, hCutLe, hSameHeight k]
  have hPoint (k : ℕ) (i : Fin n) (s : ℝ) :
      OrbitSurface.projection Γ (point k i s) ∈ region k := by
    apply subset_closure
    rw [cuspClassRegionAt_representative,
      ← range_actualOpenCuspCylinder Γ γ.val P q hForm hq (e k) (he k).1]
    refine ⟨((phaseAt i s : AddCircle q), ⟨terminalHeight k i, hHigh k i⟩), ?_⟩
    change actualCylinderInclusion Γ γ.val P q hForm
      ((phaseAt i s : AddCircle q), terminalHeight k i) =
      OrbitSurface.projection Γ (P • logHeightPoint (terminalHeight k i) (phaseAt i s))
    rw [← ambientCuspUpper_eq_logHeightPoint]
    change _ = actualAmbientCuspMap Γ P 0 (-(terminalHeight k i), phaseAt i s)
    simpa only [zero_sub, neg_neg] using
      (actualAmbientCuspMap_eq_cylinder Γ γ.val P q hForm 0
        (-(terminalHeight k i), phaseAt i s)).symm
  have hActions (k : ℕ) : ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ region k → A.map t x = x) ∧
      (∀ i s, A.coverLift (1, point k i s) = point (k + 1) i s) := by
    let d := cut (k + 1) - cut k
    have hD : 0 ≤ d := sub_nonneg.mpr (hCutMono (Nat.le_succ k))
    have hDistinct' : Function.Injective (terminalHeight k) := by
      intro i j hEq
      apply hDistinct
      dsimp only [terminalHeight] at hEq
      linarith only [hEq]
    obtain ⟨A, hFix, hLift⟩ := finiteCut_cusp_ambient_horocycle_push_with_lifts_proved
      Δ F z hz c (e k) (he k).1 (he k).2
      (terminalHeight k) phase orient hDistinct' (hHigh k) hOrient d hD
    refine ⟨A, fun t x hx => hFix t x (fun hx' => hx (subset_closure hx')), ?_⟩
    intro i s
    have hNext : terminalHeight k i + d = terminalHeight (k + 1) i := by
      dsimp only [terminalHeight, d]
      ring
    have hOne : Real.smoothTransition ((1 : unitInterval) : ℝ) = 1 := Real.smoothTransition.one
    simpa only [point, P, q, phaseAt, add_zero, hOne, mul_one, hNext,
      ambientCuspUpper_eq_logHeightPoint] using hLift i (1 : unitInterval) s
  choose A hFixed hLift using hActions
  exact ⟨A, hHeightTop, fun _ => isClosed_closure, hRegionAnti, hRegionLimit, hPoint, hFixed, hLift⟩

end WP.Spectral.RelativeGeodesic
