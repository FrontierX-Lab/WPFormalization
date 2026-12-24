import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOldPhysicalFrontier
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPhysicalStripSignedFrontier

/-! Local physical signed equations along the whole frontier of the actual rounded side. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace WP.Spectral.RelativeGeodesic

open Set Filter _root_.Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "X" => Space Γ Y
local notation "K" => ConnectedComponents (boundary Γ Y)

private theorem mem_frontier_iff_of_eventually_eq {T : Type*} [TopologicalSpace T]
    {A B : Set T} {x : T} (hEq : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    x ∈ frontier A ↔ x ∈ frontier B := by
  obtain ⟨U, hSub, hU, hx⟩ := _root_.mem_nhds_iff.mp hEq
  exact frontier_eqOn_of_eqOn_open hU (fun _ hy => hSub hy) x hx

/-- Away from the finitely many old contacts, the assigned side has the
signed physical equation of one unchanged old curve or one strip seam. -/
theorem finiteCut_assigned_frontier_has_local_physical_equation
    {δ ε R : ℝ} {E : Set X} (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hE : SmoothRelativeCut Γ Y E) (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    {x : X}
    (hx : x ∈ frontier (assignedRelativeSide E Q.strip Q.fill Q.empty))
    (hxInt : x ∈ relativeInterior Γ Y)
    (hxNot : x ∉ frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
       ⋃ k ∈ Q.empty, frontier (Q.strip k))) :
    PhysicalSignedFrontierNeighborhood Γ Y (assignedRelativeSide E Q.strip Q.fill Q.empty) x := by
  let D := assignedRelativeSide E Q.strip Q.fill Q.empty
  have hSeam (k : K) (hk : k ∈ Q.fill ∨ k ∈ Q.empty) (fill : Bool)
      (hEq : ∀ᶠ y in 𝓝 x, y ∈ D ↔ y ∈ (if fill then Q.strip k else (closure (Q.strip k))ᶜ)) :
      PhysicalSignedFrontierNeighborhood Γ Y D x := by
    obtain ⟨_, n, m, f, a, hf, ha, hff, haa, hfa, hfront, hRadii⟩ := hQ
    obtain ⟨r, hr, hrw, hrR, hStrip, _, _, _⟩ := hRadii k hk
    have hInternal := Q.internal_seam k hk
    have hFront : x ∈ frontier (if fill then Q.strip k else (closure (Q.strip k))ᶜ) :=
      (mem_frontier_iff_of_eventually_eq hEq).mp hx
    have hxStrip : x ∈ frontier (Q.strip k) := by
      cases fill
      · change x ∈ frontier (closure (Q.strip k))ᶜ at hFront
        have hReg : interior (closure (Q.strip k)) = Q.strip k := by
          rw [hStrip]
          exact finiteCut_metric_strip_regularOpen Δ F hs hd z hz k hr hrw
            (by simpa only [← hStrip] using hInternal)
        rw [frontier_compl, frontier, closure_closure, hReg] at hFront
        rwa [frontier, (Q.open_strip k).interior_eq]
      · exact hFront
    exact PhysicalSignedFrontierNeighborhood.congr_near Γ Y
      (finiteCut_metric_strip_signed_frontier Δ F hs hd z hz k hr hrw
        hStrip hInternal hxStrip fill) (hEq.mono fun _ hy => hy.symm)
  rcases assignedRelativeSide_frontier_locally_off_contacts hE.1 Q.open_strip Q.separate
      Q.disjoint_strips hx hxNot with hOld | hFill | hEmpty
  · have hxE : x ∈ frontier E := (mem_frontier_iff_of_eventually_eq hOld).mp hx
    exact PhysicalSignedFrontierNeighborhood.congr_near Γ Y
      (smoothRelativeCut_old_signed_frontier Γ Y (pieceDomain_invariant Δ F z) hE hxE hxInt)
      (hOld.mono fun _ hy => hy.symm)
  · obtain ⟨k, hk, hEq⟩ := hFill
    exact hSeam k (Or.inl hk) true hEq
  · obtain ⟨k, hk, hEq⟩ := hEmpty
    exact hSeam k (Or.inr hk) false hEq

/-- Rounding the same assigned finite-cut side gives the original length
and area bounds and a regular signed equation at every frontier point. -/
theorem finiteCut_round_assigned_side_local_physical_equations
    [IsFiniteMeasure (canonicalArea Γ Y)] {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hE : SmoothRelativeCut Γ Y E) (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    (hε : 0 < ε) :
    let D := assignedRelativeSide E Q.strip Q.fill Q.empty
    ∃ A extra changed : Set X,
      IsOpen A ∧ interior (closure A) = A ∧ IsCompact (frontier A) ∧
      frontier A ⊆ relativeInterior Γ Y ∧
      (∀ x ∈ frontier A, PhysicalSignedFrontierNeighborhood Γ Y A x) ∧
      frontier A ⊆ frontier D ∪ extra ∧
      (A \ D) ∪ (D \ A) ⊆ changed ∧
      (Measure.hausdorffMeasure 1 : Measure X) extra ≤ ENNReal.ofReal ε ∧
      (canonicalArea Γ Y).real changed ≤ ε := by
  let D := assignedRelativeSide E Q.strip Q.fill Q.empty
  let S := frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
    ⋃ k ∈ Q.empty, frontier (Q.strip k))
  obtain ⟨n, contact, above, chart, L, hCharts, hDisjoint⟩ :=
    finiteCut_regularClosingStrips_disjoint_corner_charts_smooth Δ F hs hd z hz Q hE hQ
  obtain ⟨A, extra, changed, hOpen, hReg, hCompact, hInside, hLocal, hFront, hDiff,
    hLen, hArea, hClosed, hSupport⟩ :=
    finiteCut_round_assigned_side_in_corner_charts_with_support Δ F hs hd z hz Q hE hQ
      chart above (fun i => (hCharts i).1) (fun i => (hCharts i).2.1) hDisjoint
      (fun i => (hCharts i).2.2.2.1) L (fun i => (hCharts i).2.2.2.2.1) hε
  refine ⟨A, extra, changed, hOpen, hReg, hCompact, hInside, ?_, hFront, hDiff, hLen, hArea⟩
  have hContactCover : S ⊆ ⋃ i, range (chart i) := by
    intro x hx
    let i := contact.symm ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨i, ⟨(0, 0), (hCharts i).2.2.1.trans
      (congrArg (Subtype.val : S → X) (contact.apply_symm_apply ⟨x, hx⟩))⟩⟩
  intro x hx
  by_cases hxChart : x ∈ ⋃ i, range (chart i)
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxChart
    obtain ⟨t, ht, hRound⟩ := hLocal i
    exact smoothPhysicalCornerChart_rounded_side_signed_neighborhood Δ F z (chart i)
      (hCharts i).1 (hCharts i).2.1 (hCharts i).2.2.2.2.2 t (above i) hRound hxi
  · have hxS : x ∉ S := fun hxS => hxChart (hContactCover hxS)
    have hxOut : x ∉ changed := fun hxC => (hSupport hxC).elim hxChart hxS
    have hEq : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ D := by
      filter_upwards [hClosed.isOpen_compl.mem_nhds hxOut] with y hy
      constructor
      · intro hA
        by_contra hD
        exact hy (hDiff (Or.inl ⟨hA, hD⟩))
      · intro hD
        by_contra hA
        exact hy (hDiff (Or.inr ⟨hD, hA⟩))
    have hxD : x ∈ frontier D := (mem_frontier_iff_of_eventually_eq hEq).mp hx
    exact PhysicalSignedFrontierNeighborhood.congr_near Γ Y
      (finiteCut_assigned_frontier_has_local_physical_equation Δ F hs hd z hz Q hE hQ
        hxD (hInside hx) hxS) (hEq.mono fun _ hy => hy.symm)

end WP.Spectral.RelativeGeodesic
