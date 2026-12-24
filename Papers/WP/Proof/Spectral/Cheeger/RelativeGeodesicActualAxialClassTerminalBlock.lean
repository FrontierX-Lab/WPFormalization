import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiClassFamily
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAlignedOriginalLifts
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiClassCompression

/-! Terminal data for an entire original axial class, with the actual
initial motion and shrinking closed neighborhoods. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Function Filter Metric Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private theorem original_same_class_reverse_deck {Γ : Subgroup SL(2, ℝ)} (γ : Γ)
    (q : ℝ → ℍ) (hDeck : ∀ t, q (t+1) = γ • q t) (t : ℝ) :
    q (-(t+1)) = γ⁻¹ • q (-t) := by
  have he := hDeck (-(t+1))
  rw [show -(t+1)+1 = -t by ring] at he
  rw [he,inv_smul_smul]

structure AxialClassTerminalBlock
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    {n : ℕ} (f : Fin n → ClosedLoop (Space Γ C)) (c : Classes.Primitive Γ) where
  initialMotion : CompactCutIsotopy Γ C
  localMotion : ℕ → CompactCutIsotopy Γ C
  region : ℕ → Set (OrbitSurface Γ)
  region_closed : ∀ k, IsClosed (region k)
  region_antitone : Antitone region
  region_limit : (⋂ k, region k) = Classes.trace Γ c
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

/-- From the one already placed original family, retain all genuine
initial and shrinking endpoint parameters in its axial terminal block. -/
theorem exists_actual_axial_class_terminal_block_of_placed
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    {n : ℕ} (hn : 0 < n) (f : Fin n → ClosedLoop (Space Γ C)) (c : Classes.Primitive Γ)
    (A : CompactCutIsotopy Γ C) (ρ : ℝ) (hρ : 0 < ρ)
    (q : Fin n → ℝ → ℍ) (reverse : Fin n → Bool)
    (hq : ∀ i, ContDiff ℝ ∞ (fun t => (q i t : ℂ)))
    (hQSimple : ∀ i, InjOn (OrbitSurface.projection Γ ∘ q i) (Ico (0 : ℝ) 1))
    (hProj : ∀ (i : Fin n) (t : unitInterval),
      OrbitSurface.projection Γ (q i (if reverse i then -t.val else t.val)) = ((f i).map t).val)
    (r : Fin n → ℝ) (hDistinct : Injective r) (hInner : ∀ i, |r i| < ρ) :
    let raw := Classes.representative Γ c
    let γ := (deckEquiv Γ).symm raw.deck
    let hγ := representedAxis_hyperbolic Γ raw γ ((deckEquiv Γ).apply_symm_apply raw.deck).symm
    let P := conjugator γ hγ
    ρ ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)) →
    (∀ i t, q i (t+1) = γ • q i t) →
    (∀ i, range (fun t : ℝ => A.coverLift (1,q i t)) = range (fun s : ℝ => P • fermiPoint (r i) s)) →
    (∀ a : ℝ, 0 < a → a ≤ 1 → ∀ i s,
      OrbitSurface.projection Γ (P • fermiPoint (a*r i) s) ∈ interior (imageDomain Γ C)) →
    ∃ B : AxialClassTerminalBlock f c, B.initialMotion = A ∧
      ∀ k, B.region k ⊆ cthickening ρ (Classes.trace Γ c) := by
  classical
  let raw := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm raw.deck
  have hRaw : raw.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply raw.deck).symm
  let hγ := representedAxis_hyperbolic Γ raw γ hRaw
  let P := conjugator γ hγ
  dsimp only
  intro hρWidth hDeck hInitialPlaced hScaled
  have hAxisTrace : OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ) = Classes.trace Γ c :=
    congrArg (fun S : Set ℍ => OrbitSurface.projection Γ '' S) (representedAxis_range_eq Γ raw γ hγ hRaw).symm
  let p (i : Fin n) (t : ℝ) := A.coverLift (1,q i t)
  have hp (i : Fin n) : ContDiff ℝ ∞ (fun t => (p i t : ℂ)) :=
    A.smooth_endpoint_coverLift (q i) (hq i)
  have hpDeck (i : Fin n) (t : ℝ) : p i (t+1) = γ • p i t := by
    change A.coverLift (1,q i (t+1)) = _
    rw [hDeck,A.coverLift_smul]
  let i₀ : Fin n := ⟨0,hn⟩
  have hQCont : Continuous (q i₀) := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (hq i₀).continuous
  let g := closedLoop_of_periodic_lift (q i₀) hQCont γ (hDeck i₀)
  let L : C(unitInterval, ℍ) := ⟨fun t => q i₀ t.val,hQCont.comp continuous_subtype_val⟩
  have hg : g.Simple := closedLoop_of_periodic_lift_simple (q i₀) hQCont γ (hDeck i₀) (hQSimple i₀)
  have hL : L 1 = (γ : SL(2, ℝ)) • L 0 := by
    change q i₀ 1 = γ • q i₀ 0
    simpa only [zero_add] using hDeck i₀ 0
  let axisTrace := OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)
  let qp (s : ℝ) := OrbitSurface.projection Γ (hyperbolicAxis γ hγ s)
  have hEll : 0 < translationLength (γ : SL(2, ℝ)) := translationLength_pos γ hγ
  have hPeriodic : Periodic qp (translationLength (γ : SL(2, ℝ))) := by
    intro t
    change OrbitSurface.projection Γ (hyperbolicAxis γ hγ (t+translationLength (γ : SL(2, ℝ)))) = OrbitSurface.projection Γ (hyperbolicAxis γ hγ t)
    rw [← hyperbolicAxis_translates γ hγ]
    exact OrbitSurface.projection_smul Γ γ _
  have hAxisClosed : IsClosed axisTrace := by
    change IsClosed (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ))
    rw [← range_comp]
    change IsClosed (range qp)
    rw [← hPeriodic.image_Icc hEll 0,zero_add]
    exact (isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp
      (isometry_hyperbolicAxis γ hγ).continuous)).isClosed
  let shrink (k : ℕ) : Icc (0 : ℝ) 1 :=
    ⟨((k : ℝ)+1)⁻¹,inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hu0 : (shrink 0).val = 1 := by norm_num [shrink]
  have huPos (k : ℕ) : 0 < (shrink k).val := inv_pos.mpr (by positivity)
  have huAnti : Antitone (fun k => (shrink k).val) := by
    intro k l hkl
    have h : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    exact inv_anti₀ (by positivity) (by linarith)
  have huZero : Tendsto (fun k => (shrink k).val) atTop (𝓝 0) := by
    simpa only [shrink,div_eq_mul_inv,one_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let region (k : ℕ) := cthickening ((shrink k).val * ρ) axisTrace
  obtain ⟨B,w,hClosed,hAnti,hLimit,hFix,hw0,hMove,hw,hWDeck,hWRange,hIn⟩ :=
    exists_actual_fermi_class_compression_with_original_parameters g hg L (fun _ => rfl) γ hL hγ
      hAxisClosed ρ hρ hρWidth shrink hu0 huPos huAnti huZero r hDistinct hInner p hp hpDeck
      (fun i => (hInitialPlaced i).subset) hScaled
  let flip (i : Fin n) (t : ℝ) := if reverse i then -t else t
  let deck (i : Fin n) : Γ := if reverse i then γ⁻¹ else γ
  let source (i : Fin n) (t : ℝ) := q i (flip i t)
  let target (k : ℕ) (i : Fin n) (t : ℝ) := w k i (flip i t)
  let R (i : Fin n) (k : ℕ) := if reverse i then -((shrink k).val * r i) else (shrink k).val * r i
  have hγi (i : Fin n) : 2 < |Matrix.trace (deck i : SL(2, ℝ)).val| := by
    by_cases he : reverse i
    · simpa only [deck,ite_eq_left he,Subgroup.coe_inv,trace_inv] using hγ
    · simpa only [deck,ite_eq_right he] using hγ
  have hOriginalModel (i : Fin n) :
      ∃ (tr : StraighteningTrace) (terminal : ℕ → LiftedCurve),
        (∀ r s, (deck i : SL(2, ℝ)) • (conjugator (deck i) (hγi i) • tr.coordinatePoint r s) =
          conjugator (deck i) (hγi i) • tr.coordinatePoint r (s+tr.initialCurve.displacement)) ∧
        (∀ t, conjugator (deck i) (hγi i) • tr.initialPoint t = source i t) ∧
        (∀ k, tr.IsTerminalCurve k (terminal k)) ∧
        ∀ k t, conjugator (deck i) (hγi i) • tr.curvePoint (terminal k) t = target k i t := by
    refine exists_actual_axial_terminal_data_of_original_lifts (deck i) (hγi i) (source i)
      ?_ ?_ (fun k => target k i) ?_ ?_ (R i) ?_ ?_
    · by_cases he : reverse i
      · simpa only [source,flip,ite_eq_left he,Function.comp_def] using (hq i).comp contDiff_neg
      · simpa only [source,flip,ite_eq_right he] using hq i
    · intro t
      by_cases he : reverse i
      · simp only [source,flip,deck,ite_eq_left he]
        change q i (-(t+1)) = (γ⁻¹ : Γ) • q i (-t)
        exact original_same_class_reverse_deck γ (q i) (hDeck i) t
      · simp only [source,flip,deck,ite_eq_right he]
        change q i (t+1) = γ • q i t
        exact hDeck i t
    · intro k
      by_cases he : reverse i
      · simpa only [target,flip,ite_eq_left he,Function.comp_def] using (hw k i).comp contDiff_neg
      · simpa only [target,flip,ite_eq_right he] using hw k i
    · intro k t
      by_cases he : reverse i
      · simp only [target,flip,deck,ite_eq_left he]
        change w k i (-(t+1)) = (γ⁻¹ : Γ) • w k i (-t)
        exact original_same_class_reverse_deck γ (w k i) (hWDeck k i) t
      · simp only [target,flip,deck,ite_eq_right he]
        change w k i (t+1) = γ • w k i t
        exact hWDeck k i t
    · by_cases he : reverse i
      · simpa only [R,ite_eq_left he,zero_mul,neg_zero] using (huZero.mul_const (r i)).neg
      · simpa only [R,ite_eq_right he,mul_zero,zero_mul] using huZero.mul_const (r i)
    · intro k x hx
      obtain ⟨t,rfl⟩ := hx
      have hm := hWRange k i (mem_range_self (flip i t))
      by_cases he : reverse i
      · have hγ' : 2 < |Matrix.trace ((γ⁻¹ : Γ) : SL(2, ℝ)).val| := by rwa [Subgroup.coe_inv,trace_inv]
        have hEq := original_fermi_parallel_range_of_inverse_deck (γ : SL(2, ℝ)) hγ hγ' ((shrink k).val * r i)
        have hTarget : w k i (flip i t) ∈ range (fun s : ℝ => conjugator (γ⁻¹ : Γ) hγ' •
            fermiPoint (-((shrink k).val * r i)) s) := hEq.symm ▸ hm
        simpa only [target,deck,R,ite_eq_left he] using hTarget
      · simpa only [target,deck,R,ite_eq_right he] using hm
  choose tr terminal hDeckPoint hInitPoint hModel hTerm using hOriginalModel
  let frame (i : Fin n) := conjugator (deck i) (hγi i)
  refine ⟨{
    initialMotion := A
    localMotion := B
    region := region
    region_closed := hClosed
    region_antitone := hAnti
    region_limit := hLimit.trans hAxisTrace
    local_fixed := hFix
    trace := tr
    frame := frame
    deck := deck
    deck_point := hDeckPoint
    initial_projection := ?_
    terminal := fun k i => terminal i k
    terminal_model := fun k i => hModel i k
    initial_endpoint := ?_
    local_endpoint := ?_
    terminal_mem := ?_
    },rfl,?_⟩
  · intro i t
    rw [hInitPoint]
    exact hProj i t
  · intro i t
    rw [hInitPoint,hTerm]
    change A.coverLift (1,q i (flip i t.val)) = w 0 i (flip i t.val)
    rw [hw0]
  · intro k i t
    rw [hTerm,hTerm]
    exact hMove k i (flip i t.val)
  · intro k i t
    rw [hTerm]
    exact hIn k i (flip i t.val)
  · intro k
    change cthickening ((shrink k).val * ρ) axisTrace ⊆ cthickening ρ (Classes.trace Γ c)
    rw [← hAxisTrace]
    exact cthickening_mono (mul_le_of_le_one_left hρ.le (shrink k).property.2) _


variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ C

include hz in
/-- The aligned actual primitive class supplies all terminal data in
its prescribed physical band. The initial motion fixes the given
different classes, and the closed regions shrink to the literal axis. -/
theorem exists_actual_axial_class_terminal_block {ι : Type*} [Finite ι]
    {n : ℕ} (hn : 0 < n) (f : Fin n → ClosedLoop X)
    (hSimple : ∀ i, (f i).Simple) (hSmooth : ∀ i, smoothClosedLoop Γ C (f i))
    (hInside : ∀ i, (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (c : Classes.Primitive Γ)
    (hRep : ∀ i, (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic (closedPieceLoopInOrbit (f i)))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0)
    (hFixed : ∀ i j, Disjoint (fixed i).trace (closedPieceLoopInOrbit (f j)).trace)
    (ρ lo hi R₀ : ℝ) (hρ : 0 < ρ) (hLo : -ρ < lo) (hHi : hi < ρ) (hR₀ : R₀ ∈ Ioo lo hi) :
    let raw := Classes.representative Γ c
    let γ := (deckEquiv Γ).symm raw.deck
    let hγ := representedAxis_hyperbolic Γ raw γ ((deckEquiv Γ).apply_symm_apply raw.deck).symm
    let P := conjugator γ hγ
    ρ ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)) →
    (∀ i (a : Γ), ((a⁻¹ * δ i * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ))) →
    (∀ r ∈ Ioo lo hi, ∀ s : ℝ, π (P • fermiPoint r s) ∈
      interior (imageDomain Γ C) \ ⋃ i, (fixed i).trace) →
    (∀ a : ℝ, 0 < a → a ≤ 1 → ∀ r ∈ Ioo lo hi, ∀ s : ℝ,
      π (P • fermiPoint (a*r) s) ∈ interior (imageDomain Γ C)) →
    ∃ B : AxialClassTerminalBlock f c,
      (∀ k, B.region k ⊆ cthickening ρ (Classes.trace Γ c)) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → B.initialMotion.coverLift (t,x) = x := by
  classical
  let raw := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm raw.deck
  have hRaw : raw.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply raw.deck).symm
  let hγ := representedAxis_hyperbolic Γ raw γ hRaw
  let P := conjugator γ hγ
  dsimp only
  intro hρWidth hExclude hBand hScaled
  choose q reverse hq hReg hDeck hProj hQSimple hQRange using fun i =>
    exists_actual_aligned_regular_lift_of_primitive_representative (f i) (hSimple i) (hSmooth i) c (hRep i)
  have hQInside (i : Fin n) (t : ℝ) : π (q i t) ∈ interior (imageDomain Γ C) := by
    have he : π (q i t) ∈ (closedPieceLoopInOrbit (f i)).trace := hQRange i ▸ mem_range_self t
    obtain ⟨s,hs⟩ := he
    have h := hInside i (mem_range_self s)
    rw [finiteCut_relativeInterior_eq Δ F z hz] at h
    rw [← hs,← componentOrbitImage_eq_domain_interior Δ F z hz]
    exact h
  have hPair : Pairwise (fun i j => Disjoint (range (π ∘ q i)) (range (π ∘ q j))) := by
    intro i j hij
    rw [hQRange i,hQRange j]
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    have he : (f j).map t = (f i).map s := Subtype.ext ht
    exact disjoint_left.mp (hDis hij) (mem_range_self s) ⟨t,he⟩
  obtain ⟨A,r,hDistinct,hRad,hInitialPlaced,hAProtect⟩ :=
    exists_actual_fermi_class_family_placement Δ F z hz γ hγ q hq hReg hQSimple hDeck hQInside hPair
      fixed hNonNull δ Lδ hLiftδ hEndδ hExclude (fun i j => (hQRange j).symm ▸ hFixed i j)
      ρ lo hi R₀ hLo hHi hR₀ hρWidth hBand
  have hInner (i : Fin n) : |r i| < ρ :=
    abs_lt.mpr ⟨hLo.trans (hRad i).1,(hRad i).2.trans hHi⟩
  obtain ⟨B,hBA,hOuter⟩ := exists_actual_axial_class_terminal_block_of_placed hn f c A ρ hρ
    q reverse hq hQSimple hProj r hDistinct hInner hρWidth hDeck hInitialPlaced
    (fun a ha ha' i s => hScaled a ha ha' (r i) (hRad i) s)
  refine ⟨B,hOuter,?_⟩
  rw [hBA]
  exact hAProtect

end WP.Spectral.RelativeGeodesic
