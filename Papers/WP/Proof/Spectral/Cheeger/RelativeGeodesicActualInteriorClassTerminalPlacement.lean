import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiClassFamily
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAlignedOriginalLifts
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiClassCompression

/-! An entire original repeated interior primitive class supplies the
original simultaneous terminal placement and its exact Wall. -/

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

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ C

include hf hs hd hz in
/-- A nonempty original family in a single actual interior primitive class
has the original terminal placement with its literal wall. Repeated
contours are first placed on distinct parallels, then compressed together
with their own original parameters and orientations. -/
theorem finiteCut_terminalPlacement_of_smooth_interior_primitive_class
    {n : ℕ} (hn : 0 < n) (D : Set X) (f : Fin n → ClosedLoop X)
    (hFront : frontier D = ⋃ i, (f i).trace)
    (hSimple : ∀ i, (f i).Simple) (hSmooth : ∀ i, smoothClosedLoop Γ C (f i))
    (hInside : ∀ i, (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (c : Classes.Primitive Γ) (hc : ¬ Classes.trace Γ c ⊆ frontier (imageDomain Γ C))
    (hRep : ∀ i, (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic (closedPieceLoopInOrbit (f i))) :
    Nonempty (CutTerminalPlacement D f (finiteCutTrace Δ hf F hs hd z hz c)) := by
  classical
  let raw := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm raw.deck
  have hRaw : raw.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply raw.deck).symm
  let hγ := representedAxis_hyperbolic Γ raw γ hRaw
  let P := conjugator γ hγ
  let width := Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))
  have hWidth : 0 < width := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (translationLength_pos γ hγ))))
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
  have hAxisTrace : π '' range (hyperbolicAxis γ hγ) = Classes.trace Γ c :=
    congrArg (fun S : Set ℍ => π '' S) (representedAxis_range_eq Γ raw γ hγ hRaw).symm
  have hRailZero (s : ℝ) : P • fermiPoint 0 s = hyperbolicAxis γ hγ s := by
    have h : fermiPoint 0 s = axis s := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [fermiPoint,axis]
    rw [h]
    rfl
  have hAxisIn := interiorCutPrimitive_axis_subset Δ F z hz ⟨c,hc⟩
  have hRailIn : Classes.trace Γ c ⊆ interior (imageDomain Γ C) := by
    rw [← componentOrbitImage_eq_domain_interior Δ F z hz]
    exact image_mono hAxisIn
  obtain ⟨a,b,_,_,h0,hBand⟩ := exists_actual_open_protected_fermi_band Γ γ hγ 0 width
    (by simpa only [abs_zero] using hWidth) (interior (imageDomain Γ C)) isOpen_interior (by
      intro s
      rw [hRailZero]
      exact hRailIn (hAxisTrace ▸ mem_image_of_mem π (mem_range_self s)))
  let ρ := min width (min (-a) b / 2)
  have hρ : 0 < ρ := lt_min hWidth (half_pos (lt_min (neg_pos.mpr h0.1) h0.2))
  have hρWidth : ρ ≤ width := min_le_left _ _
  have hSmall (r : ℝ) (hr : |r| < ρ) : r ∈ Ioo a b := by
    have h₀ : ρ ≤ min (-a) b / 2 := min_le_right _ _
    have hA : ρ ≤ -a := by linarith only [h₀,min_le_left (-a) b,h0.1]
    have hB : ρ ≤ b := by linarith only [h₀,min_le_right (-a) b,h0.2]
    exact ⟨by linarith only [(abs_lt.mp hr).1,hA],(abs_lt.mp hr).2.trans_le hB⟩
  let fixed : Empty → ClosedLoop (OrbitSurface Γ) := Empty.elim
  obtain ⟨A,r,hDistinct,hRad,hInitialPlaced,_⟩ :=
    exists_actual_fermi_class_family_placement Δ F z hz γ hγ q hq hReg hQSimple hDeck hQInside hPair
      fixed (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) ρ (-ρ/2) (ρ/2) 0
      (by linarith only [hρ]) (by linarith only [hρ]) ⟨by linarith only [hρ],half_pos hρ⟩ hρWidth (by
        intro R hR s
        have hR' : |R| < ρ := abs_lt.mpr ⟨by linarith only [hR.1,hρ],by linarith only [hR.2,hρ]⟩
        refine ⟨hBand R (hSmall R hR') s,?_⟩
        intro h
        obtain ⟨i,_⟩ := mem_iUnion.mp h
        exact i.elim)
  have hInner (i : Fin n) : |r i| < ρ := abs_lt.mpr
    ⟨by linarith only [(hRad i).1,hρ],by linarith only [(hRad i).2,hρ]⟩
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
  let axisTrace := π '' range (hyperbolicAxis γ hγ)
  let qp (s : ℝ) := π (hyperbolicAxis γ hγ s)
  have hEll : 0 < translationLength (γ : SL(2, ℝ)) := translationLength_pos γ hγ
  have hPeriodic : Periodic qp (translationLength (γ : SL(2, ℝ))) := by
    intro t
    change π (hyperbolicAxis γ hγ (t+translationLength (γ : SL(2, ℝ)))) = π (hyperbolicAxis γ hγ t)
    rw [← hyperbolicAxis_translates γ hγ]
    exact OrbitSurface.projection_smul Γ γ _
  have hAxisClosed : IsClosed axisTrace := by
    change IsClosed (π '' range (hyperbolicAxis γ hγ))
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
  let region (_ : Unit) (k : ℕ) := cthickening ((shrink k).val * ρ) axisTrace
  obtain ⟨B,w,hClosed,hAnti,hLimit,hFix,hw0,hMove,hw,hWDeck,hWRange,hIn⟩ :=
    exists_actual_fermi_class_compression_with_original_parameters g hg L (fun _ => rfl) γ hL hγ
      hAxisClosed ρ hρ hρWidth shrink hu0 huPos huAnti huZero r hDistinct hInner p hp hpDeck
      (fun i => (hInitialPlaced i).subset) (by
        intro a ha ha' i s
        apply hBand (a*r i) _ s
        apply hSmall
        rw [abs_mul,abs_of_pos ha]
        exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans_lt (hInner i))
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
  let wall : Set X := finiteCutTrace Δ hf F hs hd z hz c
  let S : Finset (Classes.Primitive Γ) := {c}
  have hWall : (Subtype.val ⁻¹' Classes.trace Γ c : Set X) = wall := by
    have he : (Subtype.val '' wall : Set (OrbitSurface Γ)) = Classes.trace Γ c :=
      finiteCutTrace_values Δ hf F hs hd z hz c
    rw [← he]
    exact Set.preimage_image_eq wall Subtype.val_injective
  have hSelected : (⋃ c' ∈ S, finiteCutTrace Δ hf F hs hd z hz c') = wall := by simp [S,wall]
  have hLIm : (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set X) =
      (⋃ c' ∈ S, finiteCutTrace Δ hf F hs hd z hz c') ∪ ∅ := by
    have hI : (⋂ k, region () k) = Classes.trace Γ c := hLimit.trans hAxisTrace
    rw [hSelected]
    calc
      _ = (Subtype.val ⁻¹' Classes.trace Γ c : Set X) := by
        change (⋃ _ : Unit, (⋂ k, Subtype.val ⁻¹' region () k : Set X)) = _
        rw [iUnion_const,← preimage_iInter,hI]
      _ = wall ∪ (∅ : Set X) := hWall.trans (union_empty wall).symm
  change Nonempty (CutTerminalPlacement D f wall)
  rw [← hSelected]
  let localMotion (k : ℕ) (_ : Unit) := B k
  refine ⟨finiteCut_terminalPlacement_of_selected_walls Δ hf F hs hd z hz D f
    S ∅ ∅ Set.finite_empty (empty_subset _) (by simpa only [S,Finset.mem_singleton,forall_eq] using hc)
    hFront A localMotion region (fun _ => ()) (fun _ => hClosed) (fun _ => hAnti)
    (fun _ _ _ _ _ hn => False.elim (hn (Subsingleton.elim _ _)))
    (fun k _ => hFix k) hLIm isClosed_empty tr frame deck hDeckPoint ?_
    (fun k i => terminal i k) (fun k i => hModel i k) ?_ ?_ ?_⟩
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

end WP.Spectral.RelativeGeodesic
