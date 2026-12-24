import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalSideGraph
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalContourGraphArc
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalPositiveGraphSheet

/-! Actual relatively compact original charts for a regular side with
finite embedded contour frontier. Each boundary chart records the one
visible written parameter arc. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Filter Function Set Metric
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "π" => OrbitSurface.projection Γ
local notation "Q" => originalLogHeightChart.symm
local notation "φ" => (π ∘ Q)

/-- The actual graph-side information on a single original coordinate
sheet, including the exact original arc through the chart. -/
structure OriginalClosedSideBoundaryChart
    {n : ℕ} (f : Fin n → ClosedLoop (Space Γ C)) (q : Fin n → ℝ → ℍ)
    (D S : Set (ℝ × ℝ)) where
  component : Fin n
  shift : Γ
  center : ℝ
  first : ℝ
  last : ℝ
  coordinates : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)
  coordinates_positive : 0 < coordinates.toContinuousLinearMap.det
  graph : ℝ → ℝ
  graph_smooth : ContDiff ℝ ∞ graph
  above : Bool
  curve_graph : ∀ t ∈ Icc first last,
    let p := coordinates (originalLogHeightChart (shift • q component t))
    p.2 = graph p.1
  center_in_arc : center ∈ Ioo first last
  arc_short : last-first < 1
  center_in_sheet : originalLogHeightChart (shift • q component center) ∈ S
  horizontal_monotone :
    let θ (s : ℝ) := (coordinates (originalLogHeightChart (shift • q component s))).1
    (0 < deriv θ center ∧ StrictMonoOn θ (Icc first last)) ∨
      (deriv θ center < 0 ∧ StrictAntiOn θ (Icc first last))
  horizontal_range : ∀ p ∈ S,
    let θ (s : ℝ) := (coordinates (originalLogHeightChart (shift • q component s))).1
    (coordinates p).1 ∈ uIcc (θ first) (θ last)
  side : ∀ p ∈ S, p ∈ D ↔
    if above then graph (coordinates p).1 < (coordinates p).2
    else (coordinates p).2 < graph (coordinates p).1
  on_graph : ∀ p ∈ S, φ p ∈ Subtype.val '' (f component).trace ↔
    (coordinates p).2 = graph (coordinates p).1
  trace_from_arc : ∀ p ∈ S, φ p ∈ Subtype.val '' (f component).trace →
    ∃ t ∈ Ioo first last, originalLogHeightChart (shift • q component t) = p
  other_traces_avoided : ∀ (j : Fin n), j ≠ component → ∀ p ∈ S,
    φ p ∉ Subtype.val '' (f j).trace

/-- Every point of the physical interior has an actual relatively compact
injective original graph-side chart, or has a chart entirely on one
side of the original frontier. -/
theorem actual_original_closed_side_flux_chart_cover
    {n : ℕ} (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C))
    (hD : IsOpen D) (hReg : interior (closure D) = D)
    (hSimple : ∀ i, (f i).Simple)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (hFront : frontier D = ⋃ i, (f i).trace)
    (q : Fin n → ℝ → ℍ) (δ : Fin n → Γ)
    (hq : ∀ i, ContDiff ℝ ∞ (fun s => (q i s : ℂ)))
    (hqReg : ∀ i t, deriv (fun s => (q i s : ℂ)) t ≠ 0)
    (hqProj : ∀ i (t : unitInterval), π (q i t.val) = ((f i).map t).val)
    (hqDeck : ∀ i t, q i (t+1) = δ i • q i t) :
    let J := interior (imageDomain Γ C)
    let D₀ := φ ⁻¹' interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
    ∀ p ∈ φ ⁻¹' J, ∃ S : Set (ℝ × ℝ),
      IsOpen S ∧ p ∈ S ∧ IsCompact (closure S) ∧ Set.InjOn φ S ∧ φ '' S ⊆ J ∧
        (S ⊆ D₀ ∨ Disjoint S D₀ ∨ Nonempty (OriginalClosedSideBoundaryChart f q D₀ S)) := by
  let J := interior (imageDomain Γ C)
  let E := interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
  let D₀ := φ ⁻¹' E
  have hφ : Continuous φ := (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  have hφO : IsOpenMap φ := (OrbitSurface.projection_isCoveringMap Γ).isOpenMap.comp originalLogHeightChart.symm.isOpenMap
  obtain ⟨hE,hEreg,hSide⟩ := regular_relative_side_ambient_interior (imageDomain Γ C) D hD hReg
  obtain ⟨hD₀,hD₀Reg,hD₀Front⟩ := regular_open_pullback_frontier φ hφ hφO E hE hEreg
  change IsOpen D₀ at hD₀
  change interior (closure D₀) = D₀ at hD₀Reg
  change frontier D₀ = φ ⁻¹' frontier E at hD₀Front
  have hSmall (p : ℝ × ℝ) (N : Set (ℝ × ℝ)) (hN : IsOpen N) (hp : p ∈ N) :
      ∃ S : Set (ℝ × ℝ), IsOpen S ∧ p ∈ S ∧ IsCompact (closure S) ∧ S ⊆ N ∧ InjOn φ S := by
    obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ (Q p)
    let B := N ∩ Q ⁻¹' ball (Q p) r
    have hB : IsOpen B := hN.inter (isOpen_ball.preimage originalLogHeightChart.symm.continuous)
    obtain ⟨η,hη,hηB⟩ := Metric.isOpen_iff.mp hB p ⟨hp,mem_ball_self hr⟩
    refine ⟨ball p η,isOpen_ball,mem_ball_self hη,
      (isCompact_closedBall p η).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      fun x hx => (hηB hx).1,?_⟩
    intro x hx y hy he
    apply originalLogHeightChart.symm.injective
    exact congrArg Subtype.val (hIso.injective (a₁ := ⟨Q x,(hηB hx).2⟩)
      (a₂ := ⟨Q y,(hηB hy).2⟩) he)
  change ∀ p ∈ φ ⁻¹' J, ∃ S : Set (ℝ × ℝ),
    IsOpen S ∧ p ∈ S ∧ IsCompact (closure S) ∧ Set.InjOn φ S ∧ φ '' S ⊆ J ∧
      (S ⊆ D₀ ∨ Disjoint S D₀ ∨ Nonempty (OriginalClosedSideBoundaryChart f q D₀ S))
  intro p hp
  by_cases hpF : p ∈ frontier D₀
  · let z : Space Γ C := ⟨φ p,interior_subset hp⟩
    have hpE : z.val ∈ frontier E := by
      rw [hD₀Front] at hpF
      exact hpF
    have hzF : z ∈ frontier D := ((hSide z hp).2).mp hpE
    obtain ⟨i,s,hs⟩ := mem_iUnion.mp (hFront ▸ hzF)
    have hzi : z ∈ (f i).trace := ⟨s,hs⟩
    have hBase : π (q i s.val) = π (Q p) := (hqProj i s).trans (congrArg Subtype.val hs)
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ (q i s.val) (Q p)).mp hBase
    let r (t : ℝ) := a • q i t
    obtain ⟨hr,hrReg⟩ := contDiff_regular_actual_mobius_lift (a : SL(2, ℝ)) (q i) (hq i) (hqReg i)
    have hrBase : r s.val = Q p := ha
    have hrπ (t : ℝ) : π (r t) = π (q i t) := OrbitSurface.projection_smul Γ a (q i t)
    have hrProj (t : unitInterval) : π (r t.val) = ((f i).map t).val :=
      (hrπ _).trans (hqProj i t)
    have hrPer : Periodic (π ∘ r) 1 := by
      intro t
      change π (r (t+1)) = π (r t)
      rw [hrπ,hrπ,hqDeck]
      exact OrbitSurface.projection_smul Γ (δ i) (q i t)
    let Ex := ⋃ j : {j : Fin n // j ≠ i}, Subtype.val '' (f j.val).trace
    let N := J \ Ex
    have hEx : IsClosed Ex := isClosed_iUnion_of_finite fun j => by
      change IsClosed (Subtype.val '' range (f j.val).map)
      rw [← range_comp]
      exact (isCompact_range (continuous_subtype_val.comp (f j.val).map.continuous)).isClosed
    have hN : IsOpen N := isOpen_interior.sdiff hEx
    have hpEx : φ p ∉ Ex := by
      intro h
      obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp h
      have he' : y = z := Subtype.ext he
      exact disjoint_left.mp (hDis j.property.symm) hzi (he' ▸ hy)
    have hrN : π (r s.val) ∈ N := by
      rw [hrBase]
      exact ⟨hp,hpEx⟩
    obtain ⟨e,g,inv,U,he,hU,hrU,hUinj,hUN,hg,hInv,hInvT,hG,hRight,hGraph⟩ :=
      original_periodic_contour_positive_log_height_graph_sheet (f i) (hSimple i) r hr hrProj hrPer s.val (hrReg s.val)
        N hN hrN
    obtain ⟨u,v,W,hUs,hVs,hLen,hW,hrW,hWU,hParam,hMon,hRange,hArc⟩ :=
      original_contour_graph_sheet_selects_one_parameter_arc (f i) (hSimple i) r hr hrProj hrPer s.val
        (hrReg s.val) e g inv hg U hU hrU hUinj hInv hInvT hG (hRight.mono fun _ h => h.1)
    let eH := e.toHomeomorph
    let Ω := (eH ∘ originalLogHeightChart) '' W
    let D₁ := eH.symm ⁻¹' D₀
    have hΩ : IsOpen Ω := (eH.isOpenMap.comp originalLogHeightChart.isOpenMap) _ hW
    have hpΩ : eH p ∈ Ω := by
      refine ⟨r s.val,hrW,?_⟩
      change eH (originalLogHeightChart (r s.val)) = eH p
      rw [hrBase,originalLogHeightChart.apply_symm_apply]
    obtain ⟨hD₁,hD₁Reg,hD₁Front⟩ := regular_open_pullback_frontier eH.symm
      eH.symm.continuous eH.symm.isOpenMap D₀ hD₀ hD₀Reg
    change frontier D₁ = eH.symm ⁻¹' frontier D₀ at hD₁Front
    have hΩGraph (x : ℝ × ℝ) (hx : x ∈ Ω) : x ∈ frontier D₁ ↔ x.2 = g x.1 := by
      obtain ⟨y,hy,rfl⟩ := hx
      have hyN : π y ∈ N := hUN ⟨y,hWU hy,rfl⟩
      let y₀ : Space Γ C := ⟨π y,interior_subset hyN.1⟩
      have hY : y₀ ∈ frontier D ↔ π y ∈ Subtype.val '' (f i).trace := by
        rw [hFront]
        constructor
        · intro h
          obtain ⟨j,hj⟩ := mem_iUnion.mp h
          by_cases hij : j = i
          · exact ⟨y₀,hij ▸ hj,rfl⟩
          · exact (hyN.2 (mem_iUnion.mpr ⟨⟨j,hij⟩,y₀,hj,rfl⟩)).elim
        · rintro ⟨z,hz,he⟩
          exact mem_iUnion.mpr ⟨i,(show z = y₀ from Subtype.ext he) ▸ hz⟩
      change eH (originalLogHeightChart y) ∈ frontier D₁ ↔
        (e (originalLogHeightChart y)).2 = g (e (originalLogHeightChart y)).1
      rw [hD₁Front,mem_preimage,eH.symm_apply_apply,hD₀Front,mem_preimage]
      change π (Q (originalLogHeightChart y)) ∈ frontier E ↔ _
      rw [originalLogHeightChart.symm_apply_apply,(hSide y₀ hyN.1).2,hY]
      exact hGraph y (hWU hy)
    have hPGraph := (hΩGraph (eH p) hpΩ).mp
      (by rw [hD₁Front,mem_preimage,eH.symm_apply_apply]; exact hpF)
    obtain ⟨V,hV,hPV,hVΩ,hVSide⟩ := regular_open_cut_agrees_with_original_local_graph_side
      D₁ Ω hD₁ hD₁Reg hΩ g hg.continuous (eH p) hpΩ hPGraph hΩGraph
    obtain ⟨S,hS,hpS,hSC,hSV,hSI⟩ := hSmall p (eH ⁻¹' V) (hV.preimage eH.continuous) hPV
    have hSW (x : ℝ × ℝ) (hx : x ∈ S) : Q x ∈ W := by
      obtain ⟨y,hy,he⟩ := hVΩ (hSV hx)
      have he' : originalLogHeightChart y = x := eH.injective he
      rw [← he',originalLogHeightChart.symm_apply_apply]
      exact hy
    have hSN (x : ℝ × ℝ) (hx : x ∈ S) : φ x ∈ N := hUN ⟨Q x,hWU (hSW x hx),rfl⟩
    have hFlag : ∃ b : Bool, ∀ x ∈ V, x ∈ D₁ ↔
        if b then g x.1 < x.2 else x.2 < g x.1 := by
      rcases hVSide with hUp | hDown
      · exact ⟨true, by simpa only [ite_true] using hUp⟩
      · exact ⟨false, by simpa only [Bool.false_eq_true,ite_false] using hDown⟩
    obtain ⟨b,hb⟩ := hFlag
    refine ⟨S,hS,hpS,hSC,hSI,?_,Or.inr (Or.inr ⟨?_⟩)⟩
    · intro y hy
      obtain ⟨x,hx,he⟩ := hy
      exact he ▸ (hSN x hx).1
    · refine ⟨i,a,s.val,u,v,e,he,g,hg,b,?_,⟨hUs,hVs⟩,hLen,?_,hMon,?_,?_,?_,?_,?_⟩
      · exact fun t ht => congrArg Prod.snd (hParam t ht)
      · change originalLogHeightChart (r s.val) ∈ S
        rw [hrBase,originalLogHeightChart.apply_symm_apply]
        exact hpS
      · intro x hx
        simpa only [originalLogHeightChart.apply_symm_apply] using hRange (Q x) (hSW x hx)
      · intro x hx
        have h := hb (eH x) (hSV hx)
        change eH.symm (eH x) ∈ D₀ ↔ if b then g (e x).1 < (e x).2 else (e x).2 < g (e x).1 at h
        rwa [eH.symm_apply_apply] at h
      · intro x hx
        simpa only [Function.comp_apply,originalLogHeightChart.apply_symm_apply] using hGraph (Q x) (hWU (hSW x hx))
      · intro x hx hX
        obtain ⟨t,ht,h⟩ := hArc (Q x) (hSW x hx) hX
        exact ⟨t,ht,(congrArg originalLogHeightChart h).trans (originalLogHeightChart.apply_symm_apply _)⟩
      · intro j hji x hx hX
        exact (hSN x hx).2 (mem_iUnion.mpr ⟨⟨j,hji⟩,hX⟩)
  · have hV : IsOpen (φ ⁻¹' J) := isOpen_interior.preimage hφ
    by_cases hpD : p ∈ D₀
    · obtain ⟨S,hS,hpS,hSC,hSV,hSI⟩ := hSmall p (φ ⁻¹' J ∩ D₀) (hV.inter hD₀) ⟨hp,hpD⟩
      have hSI' : φ '' S ⊆ J := by
        intro y hy
        obtain ⟨x,hx,he⟩ := hy
        exact he ▸ (show φ x ∈ J from (hSV hx).1)
      exact ⟨S,hS,hpS,hSC,hSI,hSI',Or.inl (hSV.trans inter_subset_right)⟩
    · have hpc : p ∉ closure D₀ := by
        rw [frontier,hD₀.interior_eq] at hpF
        exact fun h => hpF ⟨h,hpD⟩
      obtain ⟨S,hS,hpS,hSC,hSV,hSI⟩ := hSmall p (φ ⁻¹' J ∩ (closure D₀)ᶜ)
        (hV.inter isClosed_closure.isOpen_compl) ⟨hp,hpc⟩
      have hSI' : φ '' S ⊆ J := by
        intro y hy
        obtain ⟨x,hx,he⟩ := hy
        exact he ▸ (show φ x ∈ J from (hSV hx).1)
      exact ⟨S,hS,hpS,hSC,hSI,hSI',
        Or.inr (Or.inl (disjoint_left.mpr fun _ hx hd => (hSV hx).2 (subset_closure hd)))⟩

end WP.Spectral.RelativeGeodesic
