import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualEitherFermiSide
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiReferenceTranslation

/-! Remove the crossings of the original contour, place it on the
regular parallel, then take that parallel to its prescribed exact level. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar WP.Topology.SimpleLoopPrimitive
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Place the whole original regular Fermi contour at the prescribed
physical parallel. Intersections with a chosen regular auxiliary rail
are removed by the actual finite ambient motion. The exact original
lift parameter and all protected companions persist throughout. -/
theorem exists_actual_original_fermi_parallel_placement_in_protected_band {ι : Type*} [Finite ι]
    (X : SurfaceGroup) (l : SL2Lift (Deck X)) (hΔ : Δ ≤ l.group)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0)
    (hExclude : ∀ i (c : Γ), ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ)))
    (ρ lo hi R : ℝ) (hLo : -ρ < lo) (hHi : hi < ρ) (hR : R ∈ Ioo lo hi)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) :
    let P := conjugator γ hγ
    (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) →
    (∀ r ∈ Ioo lo hi, ∀ s : ℝ, π (P • fermiPoint r s) ∈
      interior (imageDomain Γ C) \ ⋃ i, (fixed i).trace) →
    ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t + 1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  let P := conjugator γ hγ
  let Rail (r : ℝ) := range (fun s : ℝ => π (P • fermiPoint r s))
  let a := (-ρ + min lo 0)/2
  let b := (max hi 0 + ρ)/2
  have hρPos : 0 < ρ := by linarith only [hLo,hHi,hR.1,hR.2]
  have hLower : -ρ < a := by
    have he : -ρ < min lo 0 := lt_min hLo (neg_lt_zero.mpr hρPos)
    dsimp [a]
    linarith only [he]
  have hUpper : b < ρ := by
    have he : max hi 0 < ρ := max_lt hHi hρPos
    dsimp [b]
    linarith only [he]
  have hA : a < min lo 0 := by dsimp [a] at hLower ⊢; linarith only [hLower]
  have hB : max hi 0 < b := by dsimp [b] at hUpper ⊢; linarith only [hUpper]
  have hZero : 0 ∈ Ioo a b := ⟨hA.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hB⟩
  have hBand : Ioo lo hi ⊆ Ioo a b := fun _ hx =>
    ⟨(hA.trans_le (min_le_left _ _)).trans hx.1,hx.2.trans ((le_max_left _ _).trans_lt hB)⟩
  dsimp only
  intro hFixedq hProtected
  have hInRail (r : ℝ) (hr : r ∈ Ioo lo hi) : Rail r ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨s,rfl⟩
    exact (hProtected r hr s).1
  have hFixedRail (r : ℝ) (hr : r ∈ Ioo lo hi) (i : ι) : Disjoint (fixed i).trace (Rail r) :=
    disjoint_left.mpr (by rintro _ hi ⟨s,rfl⟩; exact (hProtected r hr s).2 (mem_iUnion.mpr ⟨i,hi⟩))
  obtain ⟨r,A,p,hr,hAEnd,hPDeck,hAFix,hDis,hp,hpReg,hpSimple,hpIn⟩ :=
    exists_actual_cut_motion_avoiding_a_regular_fermi_rail Δ F z hz X l hΔ q γ hDeck hγ hq
      hReg hSimple hInterior fixed hNonNull hFixedq ρ a b lo hi hLower hZero hUpper hρ
      (hR.1.trans hR.2) hBand (fun r hr s => (hProtected r hr s).1) hFixedRail
  have hFixedp (i : ι) : Disjoint (fixed i).trace (range (π ∘ p)) := by
    apply disjoint_left.mpr
    rintro y hy ⟨t,ht⟩
    obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective Γ y
    have hx' : π x ∈ (fixed i).trace := hx.symm ▸ hy
    have hOld : A.map 1 (π x) = π x := by
      have he := A.coverLift_projected 1 x
      rw [hAFix i 1 x hx'] at he
      exact he.symm
    have hNew : A.map 1 (π (q t)) = y := by
      have he := (A.coverLift_projected 1 (q t)).symm
      rw [hAEnd t] at he
      exact he.trans ht
    have hh : π (q t) = y := (A.map 1).injective (hNew.trans (hx ▸ hOld).symm)
    exact disjoint_left.mp (hFixedq i) hy ⟨t,hh⟩
  have hrTube : |r| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) :=
    (abs_lt.mpr ⟨hLo.trans hr.1,hr.2.trans hHi⟩).trans_le hρ
  obtain ⟨B,v,hBEnd,_,_,_,_,hVRange,hBFix⟩ :=
    exists_actual_original_fermi_parallel_placement_of_disjoint Δ F z hz γ hγ r hrTube p hp
      hpReg hpSimple hPDeck hpIn fixed hNonNull δ Lδ hLiftδ hEndδ hExclude
      (hInRail r hr) hDis hFixedp (hFixedRail r hr)
  have hCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  let f := closedLoop_of_periodic_lift q hCont γ hDeck
  let L : C(unitInterval, ℍ) := ⟨fun t => q t.val,hCont.comp continuous_subtype_val⟩
  have hf : f.Simple := closedLoop_of_periodic_lift_simple q hCont γ hDeck hSimple
  have hLEnd : L 1 = (γ : SL(2, ℝ)) • L 0 := by
    change q 1 = γ • q 0
    simpa only [zero_add] using hDeck 0
  obtain ⟨D,hDAction,hDFix⟩ := exists_actual_cut_fermi_reference_translation Γ C f hf L
    (fun _ => rfl) γ hLEnd hγ ρ hρ lo hi r R hLo hHi hr hR (⋃ i, (fixed i).trace) hProtected
  let M := (A.followedBy B).followedBy D
  let w (t : ℝ) := M.coverLift (1,q t)
  have hW (t : ℝ) : w t = D.coverLift (1,v t) := by
    change ((A.followedBy B).followedBy D).coverLift (1,q t) = _
    rw [CompactCutIsotopy.coverLift_followedBy,CompactCutIsotopy.coverLift_followedBy,hAEnd,← hBEnd]
  have hRange : range w = range (fun s : ℝ => P • fermiPoint R s) := by
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      obtain ⟨s,hs⟩ := hVRange ▸ mem_range_self t
      exact ⟨s,by rw [hW t,← hs,hDAction]⟩
    · rintro _ ⟨s,rfl⟩
      have hs : P • fermiPoint r s ∈ range (fun u : ℝ => P • fermiPoint r u) := mem_range_self s
      have hv : P • fermiPoint r s ∈ range v := hVRange.symm ▸ hs
      obtain ⟨t,ht⟩ := hv
      exact ⟨t,by rw [hW t,ht,hDAction]⟩
  have hWDeck (t : ℝ) : w (t+1) = γ • w t := by
    change M.coverLift (1,q (t+1)) = _
    rw [hDeck,M.coverLift_smul]
  obtain ⟨hw,hwReg,hwSimple⟩ := M.regular_endpoint_coverLift q hq hReg
  refine ⟨M,w,fun _ => rfl,hWDeck,hw,hwReg,hwSimple _ hSimple,hRange,?_⟩
  intro i t x hx
  change ((A.followedBy B).followedBy D).coverLift (t,x) = x
  rw [CompactCutIsotopy.coverLift_followedBy,CompactCutIsotopy.coverLift_followedBy,
    hAFix i t x hx,hBFix i t x hx,hDFix t x (mem_iUnion.mpr ⟨i,hx⟩)]

end WP.Spectral.RelativeGeodesic
