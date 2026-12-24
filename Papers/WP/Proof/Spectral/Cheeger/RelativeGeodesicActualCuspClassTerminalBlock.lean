import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspClassFamily
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspTerminalData
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCuspMotionSequence

/-! Original cusp terminal data for a whole repeated peripheral class. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

structure CuspClassTerminalBlock
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    {n : ℕ} (f : Fin n → ClosedLoop (Space Γ C)) where
  initialMotion : CompactCutIsotopy Γ C
  localMotion : ℕ → CompactCutIsotopy Γ C
  region : ℕ → Set (OrbitSurface Γ)
  region_closed : ∀ k, IsClosed (region k)
  region_antitone : Antitone region
  region_limit : (⋂ k, region k) = ∅
  local_fixed : ∀ k t x, x ∉ region k → (localMotion k).map t x = x
  trace : Fin n → StraighteningTrace
  frame : Fin n → SL(2, ℝ)
  deck : Fin n → Γ
  deck_point : ∀ i r s,
    (deck i : SL(2, ℝ)) • (frame i • (trace i).coordinatePoint r s) =
      frame i • (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement)
  initial_projection : ∀ (i : Fin n) (t : unitInterval),
    OrbitSurface.projection Γ (frame i • (trace i).initialPoint t.val) = ((f i).map t).val
  terminal : ℕ → Fin n → LiftedCurve
  terminal_model : ∀ k i, (trace i).IsTerminalCurve k (terminal k i)
  initial_endpoint : ∀ i (t : unitInterval),
    initialMotion.coverLift (1,frame i • (trace i).initialPoint t.val) =
      frame i • (trace i).curvePoint (terminal 0 i) t.val
  local_endpoint : ∀ k i (t : unitInterval),
    (localMotion k).coverLift (1,frame i • (trace i).curvePoint (terminal k i) t.val) =
      frame i • (trace i).curvePoint (terminal (k+1) i) t.val
  terminal_mem : ∀ k i (t : unitInterval),
    OrbitSurface.projection Γ (frame i • (trace i).curvePoint (terminal k i) t.val) ∈ region k

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

set_option maxHeartbeats 1600000 in
-- The exact coordinate comparisons retain the dependent original source parameters.
include hz in
/-- One naturally aligned family of original cusp lifts determines all
terminal data, retaining the orientation of each source parameter. -/
theorem exists_actual_cusp_class_terminal_block_of_placed
    {n : ℕ} (f : Fin n → ClosedLoop (Space Γ C)) (c : ParabolicCuspClass Γ)
    (A : CompactCutIsotopy Γ C) (γ : Γ) (L : ℝ)
    (e₀ : ℝ) (he₀ : 0 < e₀) (heMax : e₀ ≤ finiteCutCuspDepth Δ F z hz / 2)
    (hForm : inFrame (cuspClassFrame Γ c) γ.val = unipotent L ∨
      inFrame (cuspClassFrame Γ c) γ.val = -unipotent L)
    (q : Fin n → ℝ → ℍ) (reverse : Fin n → Bool)
    (hq : ∀ i, ContDiff ℝ ∞ (fun t => (q i t : ℂ)))
    (hDeck : ∀ i t, q i (t + 1) = γ • q i t)
    (hProj : ∀ (i : Fin n) (t : unitInterval),
      π (q i (if reverse i then -t.val else t.val)) = ((f i).map t).val)
    (H : Fin n → ℝ) (hDistinct : Injective H)
    (hFirst : ∀ i, cuspCutHeight (cuspClassShift Γ c) e₀ < H i)
    (hPlaced : ∀ i, range (fun t : ℝ => A.coverLift (1, q i t)) =
      range (fun s : ℝ => (cuspClassFrame Γ c) • ambientCuspUpper 0 (-(H i), s))) :
    ∃ B : CuspClassTerminalBlock f, B.initialMotion = A ∧
      ∀ k, B.region k ⊆ closure (cuspClassRegionAt Γ e₀ c) := by
  classical
  let P := cuspClassFrame Γ c
  let base := cuspClassShift Γ c
  have hBaseNe : base ≠ 0 := cuspClassShift_ne_zero Γ c
  let e (k : ℕ) := e₀ * (1/2 : ℝ)^k
  have hHalf : (0 : ℝ) < 1/2 := by norm_num
  have hHalfLe : (1/2 : ℝ) ≤ 1 := by norm_num
  have he (k : ℕ) : 0 < e k ∧ e k ≤ e₀ := by
    exact ⟨mul_pos he₀ (pow_pos hHalf k),
      mul_le_of_le_one_right he₀.le (pow_le_one₀ hHalf.le hHalfLe)⟩
  have hAnti : Antitone e := fun k l hkl =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hHalf.le hHalfLe hkl) he₀.le
  have hZero : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hHalf.le (by norm_num)).const_mul e₀
    simpa only [mul_zero] using h
  let cut (k : ℕ) := cuspCutHeight base (e k)
  let h (k : ℕ) (i : Fin n) := H i + cut k - cut 0
  let region (k : ℕ) := closure (cuspClassRegionAt Γ (e k) c)
  let flip (i : Fin n) (t : ℝ) := if reverse i then -t else t
  let deck (i : Fin n) : Γ := if reverse i then γ⁻¹ else γ
  let shift (i : Fin n) : ℝ := if reverse i then -L else L
  let source (i : Fin n) (t : ℝ) := q i (flip i t)
  let w₀ (i : Fin n) (t : ℝ) := A.coverLift (1, source i t)
  let d := originalCuspSecantChart P false
  let θ (i : Fin n) (t : ℝ) := (d (w₀ i t)).re
  let w (k : ℕ) (i : Fin n) (t : ℝ) := P • logHeightPoint (h k i) (θ i t)
  have hFirst' (i : Fin n) : cuspCutHeight base (e 0) < H i := by
    simpa only [e, pow_zero, mul_one] using hFirst i
  obtain ⟨push, hHeight, hClosed, hRegionAnti, hEmpty, hHere, hFixed, hPush⟩ :=
    finiteCut_cusp_horocycle_compression_sequence Δ F z hz c e
      (fun k => ⟨(he k).1, (he k).2.trans heMax⟩) hAnti hZero
      H (fun _ => 0) (fun _ => 1) hDistinct hFirst' (fun _ => Or.inl rfl)
  have hSignedForm (i : Fin n) : inFrame P (deck i).val = unipotent (shift i) ∨
      inFrame P (deck i).val = -unipotent (shift i) := by
    by_cases hr : reverse i
    · simpa only [deck, shift, ite_eq_left hr, Subgroup.coe_inv] using
        original_cusp_frame_inverse P γ.val L hForm
    · simpa only [deck, shift, ite_eq_right hr] using hForm
  have hsmooth (i : Fin n) : ContDiff ℝ ∞ (fun t => (source i t : ℂ)) := by
    by_cases hr : reverse i
    · simpa only [source, flip, ite_eq_left hr, Function.comp_def] using (hq i).comp contDiff_neg
    · simpa only [source, flip, ite_eq_right hr] using hq i
  have hSourceDeck (i : Fin n) (t : ℝ) : source i (t + 1) = deck i • source i t := by
    by_cases hr : reverse i
    · change q i (flip i (t + 1)) = deck i • q i (flip i t)
      simp only [flip, deck, ite_eq_left hr]
      have hv := hDeck i (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at hv
      rw [hv, inv_smul_smul]
    · simpa only [source, flip, deck, ite_eq_right hr] using hDeck i t
  have hSmooth₀ (i : Fin n) : ContDiff ℝ ∞ (fun t => (w₀ i t : ℂ)) :=
    A.smooth_endpoint_coverLift _ (hsmooth i)
  have hWDeck₀ (i : Fin n) (t : ℝ) : w₀ i (t + 1) = deck i • w₀ i t := by
    change A.coverLift (1, source i (t + 1)) = _
    rw [hSourceDeck, A.coverLift_smul]
  have hLogHeight (r s : ℝ) : logHeightPoint r s = ambientCuspUpper 0 (-r, s) := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [logHeightPoint, ambientCuspUpper]
  have hChartPoint (r s : ℝ) : d (P • logHeightPoint r s) = ⟨s, r⟩ := by
    rw [hLogHeight, originalCuspSecantChart_point]
    simp
  have hInitialW (i : Fin n) (t : ℝ) : w 0 i t = w₀ i t := by
    have hMem : w₀ i t ∈ range (fun s : ℝ => P • ambientCuspUpper 0 (-(H i), s)) :=
      (hPlaced i).subset (mem_range_self (flip i t))
    obtain ⟨s, hs⟩ := hMem
    have hPt : w₀ i t = P • logHeightPoint (H i) s :=
      hs.symm.trans (congrArg (P • ·) (hLogHeight (H i) s).symm)
    change P • logHeightPoint (h 0 i) (d (w₀ i t)).re = w₀ i t
    have h0 : h 0 i = H i := by simp [h]
    rw [h0, hPt, hChartPoint]
  have hw (k : ℕ) (i : Fin n) : ContDiff ℝ ∞ (fun t => (w k i t : ℂ)) := by
    have hθSmooth : ContDiff ℝ ∞ (Complex.reCLM ∘ (⇑d ∘ w₀ i)) :=
      Complex.reCLM.contDiff.comp
        (originalCuspSecantChart_contDiff_curve P false (w₀ i) (hSmooth₀ i))
    have hθ : ContDiff ℝ ∞ (θ i) := hθSmooth
    have hPoint (t : ℝ) : w k i t = d.symm (Complex.equivRealProdCLM.symm (θ i t, h k i)) := by
      apply d.injective
      rw [d.apply_symm_apply]
      exact hChartPoint (h k i) (θ i t)
    simp only [hPoint]
    exact (originalCuspSecantChart_contDiff_inverse P false).comp
      (Complex.equivRealProdCLM.symm.contDiff.comp (hθ.prodMk contDiff_const))
  have hθStep (i : Fin n) (t : ℝ) : θ i (t + 1) = θ i t + shift i := by
    change (d (w₀ i (t + 1))).re = _
    rw [hWDeck₀]
    change (d ((deck i).val • w₀ i t)).re = _
    rw [originalCuspSecantChart_deck_add P (deck i).val false (shift i) (hSignedForm i),
      Complex.add_re, Complex.ofReal_re]
  have hWDeck (k : ℕ) (i : Fin n) (t : ℝ) : w k i (t + 1) = (deck i).val • w k i t := by
    change P • logHeightPoint (h k i) (θ i (t + 1)) =
      (deck i).val • (P • logHeightPoint (h k i) (θ i t))
    apply d.injective
    rw [originalCuspSecantChart_deck_add P (deck i).val false (shift i) (hSignedForm i),
      hChartPoint, hChartPoint, hθStep]
    apply Complex.ext <;> simp
  have hRange (k : ℕ) (i : Fin n) :
      range (w k i) ⊆ range (fun s : ℝ => P • ambientCuspUpper 0 (-(h k i), s)) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨θ i t, (congrArg (P • ·) (hLogHeight (h k i) (θ i t))).symm⟩
  have hOriginal (i : Fin n) :=
    exists_actual_cusp_terminal_data_of_original_lifts (deck i).val P (shift i) (hSignedForm i)
      (source i) (hsmooth i) (hSourceDeck i) (fun k => w k i) (fun k => hw k i)
      (fun k => hWDeck k i) (fun k => h k i) (hHeight i) (fun k => hRange k i)
  choose tr terminal hDeckPoint hInitial hModel hTerminal using hOriginal
  have hScale (i : Fin n) (t : ℝ) : base * (0 + 1 * (θ i t / base)) = θ i t := by
    rw [one_mul, zero_add, mul_div_cancel₀ _ hBaseNe]
  have hAt (k : ℕ) (i : Fin n) (t : ℝ) : π (w k i t) ∈ region k := by
    have hv := hHere k i (θ i t / base)
    change π (P • logHeightPoint (h k i) (base * (0 + 1 * (θ i t / base)))) ∈ region k at hv
    rw [hScale] at hv
    exact hv
  have hStep (k : ℕ) (i : Fin n) (t : ℝ) : (push k).coverLift (1, w k i t) = w (k+1) i t := by
    have hv := hPush k i (θ i t / base)
    change (push k).coverLift (1, P • logHeightPoint (h k i) (base * (0 + 1 * (θ i t / base)))) =
      P • logHeightPoint (h (k+1) i) (base * (0 + 1 * (θ i t / base))) at hv
    rw [hScale] at hv
    exact hv
  refine ⟨{
    initialMotion := A
    localMotion := push
    region := region
    region_closed := hClosed
    region_antitone := hRegionAnti
    region_limit := hEmpty
    local_fixed := hFixed
    trace := tr
    frame := fun _ => P
    deck := deck
    deck_point := hDeckPoint
    initial_projection := ?_
    terminal := fun k i => terminal i k
    terminal_model := fun k i => hModel i k
    initial_endpoint := ?_
    local_endpoint := ?_
    terminal_mem := ?_
    }, rfl, ?_⟩
  · intro i t
    rw [hInitial]
    exact hProj i t
  · intro i t
    rw [hInitial, hTerminal, hInitialW]
  · intro k i t
    rw [hTerminal, hTerminal]
    exact hStep k i t.val
  · intro k i t
    rw [hTerminal]
    exact hAt k i t.val
  · intro k
    have h0 : e 0 = e₀ := by simp [e]
    change region k ⊆ closure (cuspClassRegionAt Γ e₀ c)
    have hsub : region k ⊆ region 0 := hRegionAnti (Nat.zero_le k)
    simpa only [region, h0] using hsub


set_option maxHeartbeats 1600000 in
-- The block construction compares the two descriptions of the same original cusp.
include hz in
/-- From actual aligned lifts, retain the true compact placement motion,
protected companions, and common shrinking cusp support. -/
theorem exists_actual_cusp_class_terminal_block {ι : Type*} [Finite ι] {n : ℕ}
    (f : Fin n → ClosedLoop (Space Γ C)) (c : ParabolicCuspClass Γ)
    (e : ℝ) (he : 0 < e) (heMax : e ≤ finiteCutCuspDepth Δ F z hz / 2)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (L : ℝ) (hL : 0 < L)
    (hForm : inFrame (cuspClassFrame Γ c) γ.val = unipotent L ∨
      inFrame (cuspClassFrame Γ c) γ.val = -unipotent L)
    (hHeight : |L| = |cuspClassShift Γ c|)
    (regionEq : ∀ e, cuspRegion Γ e γ = cuspClassRegionAt Γ e c)
    (q : Fin n → ℝ → ℍ) (reverse : Fin n → Bool)
    (hq : ∀ i, ContDiff ℝ ∞ (fun t => (q i t : ℂ)))
    (hReg : ∀ i t, deriv (fun t => (q i t : ℂ)) t ≠ 0)
    (hSimple : ∀ i, InjOn (π ∘ q i) (Ico (0 : ℝ) 1))
    (hDeck : ∀ i t, q i (t + 1) = γ • q i t)
    (hProj : ∀ (i : Fin n) (t : unitInterval),
      π (q i (if reverse i then -t.val else t.val)) = ((f i).map t).val)
    (hInterior : ∀ i t, π (q i t) ∈ interior (imageDomain Γ C))
    (hPair : Pairwise (fun i j => Disjoint (range (π ∘ q i)) (range (π ∘ q j))))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (lifts : ι → C(unitInterval, ℍ))
    (hLift : ∀ i, π ∘ lifts i = (fixed i).map)
    (hEnd : ∀ i, lifts i 1 = (δ i : SL(2, ℝ)) • lifts i 0)
    (hExclude : ∀ i (a : Γ), ((a⁻¹ * δ i * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers γ.val)
    (hDis : ∀ j i, Disjoint (fixed j).trace (range (π ∘ q i))) :
    ∃ B : CuspClassTerminalBlock f,
      (∀ k, B.region k ⊆ closure (cuspClassRegionAt Γ e c)) ∧
      (∀ i t x, π x ∈ (fixed i).trace → B.initialMotion.coverLift (t,x) = x) := by
  have heSmall : e < 1 / 4 := by
    linarith [finiteCutCuspDepth_lt_quarter Δ F z hz]
  have hInside : cuspRegion Γ e γ ⊆ interior (imageDomain Γ C) := by
    rw [regionEq, ← componentOrbitImage_eq_domain_interior Δ F z hz]
    apply subset_closure.trans
    apply Set.Subset.trans _ (finiteCut_closed_cusp_inside Δ F z hz c)
    apply closure_mono
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    rintro x ⟨w, hw, rfl⟩
    exact ⟨w, hw.trans_le (mul_le_mul_of_nonneg_left heMax (by norm_num)), rfl⟩
  obtain ⟨A,r,hDistinct,hR,hPlaced,hFixed⟩ :=
    exists_actual_cusp_class_family_placement Δ F z hz γ hγ (cuspClassFrame Γ c) L hL
      hForm e he heSmall hInside q hq hReg hSimple hDeck hInterior hPair
      fixed hNonNull δ lifts hLift hEnd hExclude hDis
  have hExact (i : Fin n) : cuspCutHeight (cuspClassShift Γ c) e < -r i := by
    have hc : cuspCutHeight L e = cuspCutHeight (cuspClassShift Γ c) e := by
      simp only [cuspCutHeight, hHeight]
    have hi := hR i
    rw [hc] at hi
    linarith only [hi]
  obtain ⟨B,hMotion,hRegion⟩ := exists_actual_cusp_class_terminal_block_of_placed Δ F z hz
    f c A γ L e he heMax hForm q reverse hq hDeck hProj (fun i => -r i)
    (neg_injective.comp hDistinct) hExact (by
      intro i
      simpa only [neg_neg, originalCuspChartPoint_eq, ite_true] using hPlaced i)
  exact ⟨B,hRegion,fun i t x hx => by rw [hMotion]; exact hFixed i t x hx⟩

end WP.Spectral.RelativeGeodesic
