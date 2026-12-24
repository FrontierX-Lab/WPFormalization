import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCuffReferenceLevels
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualProtectedFermiBand
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc

/-! The canonical Fermi frame of any actual cuff representative has one
genuine protected inward half-band in the same finite cut. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Function Metric Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicCollar

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hs hd hz in
/-- The actual written lift of the given intrinsic cuff class is precisely
one of the original ambient cut lines, in its own representative frame. -/
theorem original_cuff_representative_axis_eq_ambient_cut_lift
    (c : Classes.Primitive Γ) (hc : Classes.trace Γ c ⊆ frontier (imageDomain Γ C)) :
    let raw := Classes.representative Γ c
    let γ := (deckEquiv Γ).symm raw.deck
    let hγ := representedAxis_hyperbolic Γ raw γ ((deckEquiv Γ).apply_symm_apply raw.deck).symm
    ∃ (a : Classes.Primitive Δ) (_ha : a ∈ F) (d : Δ),
      range (hyperbolicAxis γ hγ) = axisLift Δ a d ∧ axisLift Δ a d ⊆ frontier C := by
  let raw := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm raw.deck
  let hγ := representedAxis_hyperbolic Γ raw γ ((deckEquiv Γ).apply_symm_apply raw.deck).symm
  let P := conjugator γ hγ
  have hFront : range raw.axis ⊆ frontier C := by
    intro x hx
    rw [← preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
    exact hc ⟨x,hx,rfl⟩
  have hx := hFront (mem_range_self (f := raw.axis) 0)
  have hCut := pieceDomain_frontier_subset_cut Δ F z hz hx
  obtain ⟨L,hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hCut)
  obtain ⟨hLF,hxL⟩ := mem_iUnion.mp hL
  obtain ⟨a,ha,d,rfl⟩ := hLF
  have hAxis := cut_lift_whole_frontier Δ F hs hd z hz a ha d (raw.axis 0) hxL hx
  have hRaw : range raw.axis = range (conjugateAxis P) :=
    representedAxis_range_eq Γ raw γ hγ ((deckEquiv Γ).apply_symm_apply raw.deck).symm
  have hLine : axisLift Δ a d = range (conjugateAxis (liftFrame Δ a d)) :=
    axisLift_eq_normalized Δ a d
  refine ⟨a,ha,d,?_,hAxis⟩
  change range (conjugateAxis P) = axisLift Δ a d
  rw [hLine]
  apply boundaryLine_eq_of_meet C (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    P (liftFrame Δ a d) (hRaw ▸ hFront) (hLine ▸ hAxis)
  exact ⟨raw.axis 0,hRaw ▸ mem_range_self (f := raw.axis) 0,hLine ▸ hxL⟩

include hs hd hz in
/-- In the exact Fermi frame of the given original cuff class one of the
two small nonzero half-bands lies inside the cut and avoids the prescribed
compact original interior set. -/
theorem exists_actual_cuff_representative_inward_fermi_band
    (c : Classes.Primitive Γ) (hc : Classes.trace Γ c ⊆ frontier (imageDomain Γ C))
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) (hKIn : K ⊆ interior (imageDomain Γ C)) :
    let raw := Classes.representative Γ c
    let γ := (deckEquiv Γ).symm raw.deck
    let hγ := representedAxis_hyperbolic Γ raw γ ((deckEquiv Γ).apply_symm_apply raw.deck).symm
    let P := conjugator γ hγ
    let width := Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ width ∧
      ((∀ r ∈ Ioo 0 ε, ∀ s : ℝ, π (P • fermiPoint r s) ∈ interior (imageDomain Γ C) \ K) ∨
       (∀ r ∈ Ioo (-ε) 0, ∀ s : ℝ, π (P • fermiPoint r s) ∈ interior (imageDomain Γ C) \ K)) := by
  let raw := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm raw.deck
  let hγ := representedAxis_hyperbolic Γ raw γ ((deckEquiv Γ).apply_symm_apply raw.deck).symm
  let P := conjugator γ hγ
  let width := Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))
  have hw : 0 < width := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (translationLength_pos γ hγ))))
  obtain ⟨a,ha,d,hLine,hFront⟩ := original_cuff_representative_axis_eq_ambient_cut_lift Δ F hs hd z hz c hc
  let e := actualCutLiftFermiChart Δ a d
  let widthA := Real.arsinh (1 / Real.sinh (Classes.length Δ a / 2))
  have hwA : 0 < widthA := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (Classes.length_pos Δ a))))
  let ρ := min width widthA
  have hρ : 0 < ρ := lt_min hw hwA
  have hρw : ρ ≤ width := min_le_left _ _
  have hρA : ρ ≤ widthA := min_le_right _ _
  have hOpenCut (r s : ℝ) (hr : |r| < ρ) (hr₀ : r ≠ 0) : P • fermiPoint r s ∈ cutOpen Δ F := by
    let x := P • fermiPoint r s
    have hRad : |(e x).1| = |r| := by
      rw [← actual_lift_distance_Fermi,← hLine]
      simpa only [one_mul] using conjugated_fermi_axis_distance γ hγ 1 r s
    change x ∈ cutOpen Δ F
    rw [← e.symm_apply_apply x,actualCutLiftFermiChart_symm]
    apply (cutOpen_invariant Δ F d _).mpr
    apply actual_class_collar_side_mem_cutOpen Δ F hs hd a ha
    · exact hRad ▸ (hr.trans_le hρA)
    · intro he
      apply hr₀
      exact abs_eq_zero.mp (by rw [he,abs_zero] at hRad; exact hRad.symm)
  obtain ⟨ε₀,hε₀,hε₀ρ,hInward⟩ := exists_actual_cuff_target_strip_avoiding_compact Δ F hs hd z hz a ha d
    hFront ∅ isCompact_empty (empty_subset _) ρ hρ hρA
  obtain ⟨x,hx,hx₀,hxρ⟩ : ∃ x : ℍ, x ∈ cutComponent Δ F z ∧ 0 < |(e x).1| ∧ |(e x).1| < ρ := by
    rcases hInward with h | h
    · have he : ε₀/2 ∈ Ioo (0 : ℝ) ε₀ := ⟨half_pos hε₀,by linarith⟩
      refine ⟨e.symm (ε₀/2,0),(h _ he 0).1,?_⟩
      rw [e.apply_symm_apply,abs_of_pos he.1]
      exact ⟨he.1,he.2.trans_le hε₀ρ⟩
    · have he : -(ε₀/2) ∈ Ioo (-ε₀) (0 : ℝ) := ⟨by linarith,neg_lt_zero.mpr (half_pos hε₀)⟩
      refine ⟨e.symm (-(ε₀/2),0),(h _ he 0).1,?_⟩
      rw [e.apply_symm_apply,abs_neg,abs_of_pos (half_pos hε₀)]
      exact ⟨half_pos hε₀,(by linarith : ε₀/2 < ε₀).trans_le hε₀ρ⟩
  let t := originalFermiSecantChart P x
  have hxRep : P • fermiPoint t.im t.re = x := by
    apply (originalFermiSecantChart P).injective
    rw [originalFermiSecantChart_point]
  have hXRad : |(e x).1| = |t.im| := by
    rw [← actual_lift_distance_Fermi,← hLine]
    conv_lhs => rw [← hxRep]
    simpa only [one_mul] using conjugated_fermi_axis_distance γ hγ 1 t.im t.re
  have hX : t.im ∈ Ioo (-ρ) ρ := abs_lt.mp (hXRad ▸ hxρ)
  have hXnz : t.im ≠ 0 := abs_ne_zero.mp (hXRad ▸ hx₀.ne')
  have hSlab (I : Set ℝ) (hI : IsPreconnected I) (ht : t.im ∈ I)
      (hRadius : ∀ r ∈ I, |r| < ρ ∧ r ≠ 0) :
      ∀ r ∈ I, ∀ s : ℝ, P • fermiPoint r s ∈ cutComponent Δ F z := by
    let f (p : ℝ × ℝ) := P • fermiPoint p.1 p.2
    let S := f '' (I ×ˢ (univ : Set ℝ))
    have hCont : Continuous f := (continuous_const_smul P).comp fermiChart.symm.continuous
    have hConn : IsPreconnected S := (hI.prod isPreconnected_univ).image _ hCont.continuousOn
    have hS : S ⊆ cutOpen Δ F := by
      rintro _ ⟨⟨r,s⟩,⟨hr,_⟩,rfl⟩
      exact hOpenCut r s (hRadius r hr).1 (hRadius r hr).2
    have hxs : x ∈ S := ⟨(t.im,t.re),⟨ht,mem_univ _⟩,hxRep⟩
    have hSC : S ⊆ cutComponent Δ F z := by
      rw [cutComponent_eq_of_mem Δ F z x hx]
      exact hConn.subset_connectedComponentIn hxs hS
    intro r hr s
    have he : f (r,s) ∈ S := mem_image_of_mem f (show (r,s) ∈ I ×ˢ (univ : Set ℝ) from ⟨hr,mem_univ s⟩)
    exact hSC he
  have hBoundary (s : ℝ) : π (P • fermiPoint 0 s) ∈ frontier (imageDomain Γ C) := by
    have hFermi : P • fermiPoint 0 s = hyperbolicAxis γ hγ s := by
      have h : fermiPoint 0 s = axis s := by
        apply UpperHalfPlane.ext
        apply Complex.ext <;> simp [fermiPoint,axis]
      rw [h]
      rfl
    rw [hFermi]
    change hyperbolicAxis γ hγ s ∈ π ⁻¹' frontier (imageDomain Γ C)
    rw [preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
    exact hFront (hLine ▸ mem_range_self s)
  obtain ⟨lo,hi,_,_,hZero,hAvoid⟩ := exists_actual_open_protected_fermi_band Γ γ hγ 0 ρ
    (by simpa only [abs_zero] using hρ) Kᶜ hK.isClosed.isOpen_compl
    (fun s hs => (hBoundary s).2 (hKIn hs))
  let ε := min ρ (min (-lo) hi/2)
  have hε : 0 < ε := lt_min hρ (half_pos (lt_min (neg_pos.mpr hZero.1) hZero.2))
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεlo : ε ≤ -lo := by
    have he : ε ≤ min (-lo) hi/2 := min_le_right _ _
    linarith only [he,min_le_left (-lo) hi,hZero.1]
  have hεhi : ε ≤ hi := by
    have he : ε ≤ min (-lo) hi/2 := min_le_right _ _
    linarith only [he,min_le_right (-lo) hi,hZero.2]
  have hProj (r s : ℝ) (hr : r ∈ Ioo (-ε) ε)
      (hx' : P • fermiPoint r s ∈ cutComponent Δ F z) :
      π (P • fermiPoint r s) ∈ interior (imageDomain Γ C) \ K := by
    have he : lo ≤ -ε := by linarith only [hεlo]
    refine ⟨?_,hAvoid r ⟨he.trans_lt hr.1,hr.2.trans_le hεhi⟩ s⟩
    change P • fermiPoint r s ∈ π ⁻¹' interior (imageDomain Γ C)
    rw [preimage_interior Γ C (pieceDomain_invariant Δ F z),pieceDomain_interior_eq_component Δ F z hz]
    exact hx'
  refine ⟨ε,hε,hερ.trans hρw,?_⟩
  rcases lt_or_gt_of_ne hXnz with hNeg | hPos
  · right
    have hR (r : ℝ) (hr : r ∈ Ioo (-ρ) 0) : |r| < ρ ∧ r ≠ 0 := by
      rw [abs_of_neg hr.2]
      exact ⟨by linarith only [hr.1],hr.2.ne⟩
    have hAll := hSlab (Ioo (-ρ) 0) (convex_Ioo _ _).isPreconnected ⟨hX.1,hNeg⟩ hR
    exact fun r hr s => hProj r s ⟨hr.1,hr.2.trans hε⟩
      (hAll r ⟨(neg_le_neg hερ).trans_lt hr.1,hr.2⟩ s)
  · left
    have hR (r : ℝ) (hr : r ∈ Ioo 0 ρ) : |r| < ρ ∧ r ≠ 0 :=
      ⟨by simpa only [abs_of_pos hr.1] using hr.2,hr.1.ne'⟩
    have hAll := hSlab (Ioo 0 ρ) (convex_Ioo _ _).isPreconnected ⟨hPos,hX.2⟩ hR
    exact fun r hr s => hProj r s ⟨(neg_lt_zero.mpr hε).trans hr.1,hr.2⟩
      (hAll r ⟨hr.1,hr.2.trans_le hερ⟩ s)

end WP.Spectral.RelativeGeodesic
