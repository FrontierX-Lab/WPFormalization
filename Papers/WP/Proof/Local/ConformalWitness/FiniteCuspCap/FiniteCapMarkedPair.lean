import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FilledFiniteCapFrontier
import Papers.WP.Proof.Geometry.ActualFiniteCutGeometricEuler
import Papers.WP.Proof.Geometry.ActualFiniteCutMixedCoreLift
import Papers.WP.Proof.Geometry.ActualFiniteCutDepthPair
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles
import Papers.WP.Proof.External.PlanarBoundaryCapping
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FilledCapDiskGluing

/-! The old compact core of a finite waist side has its actual marked
standard planar model. Gauss--Bonnet then controls its cusp number. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set Topology MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Stage1.CoreCatalogue WP.Topology.StandardOrientable
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.Geometry.HyperbolicCusps.DepthTransport
open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

section FiniteCutPlanarity

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "J" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "B" => markedCoreBoundary Δ F hs hd z hz hf
local notation "k" => Nat.card (ParabolicCuspClass J)

private theorem planarCut_geometricGenus_eq_zero
    (hp : ∀ (Z : Set (OrbitSurface J)), Z ⊆ imageDomain J C → IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) :
    OriginalBD.geometricGenus Δ F z hz hf hs hd = 0 := by
  obtain ⟨M, m, E, _, _⟩ := OriginalBD.geometricGenus_spec Δ F z hz hf hs hd
  let Z := finiteCutCoreOrbitSet Δ F z hz
  let e := finiteCutCoreOrbitHomeomorph Δ F z hz
  have hZ : Z ⊆ imageDomain J C := by
    rintro _ ⟨p, _, rfl⟩
    exact p.property
  have hK := finiteCutCompactCore_compact Δ F z hz hf hs hd
  have hCompact : IsCompact Z := hK.image continuous_subtype_val
  let D := e '' M
  have hD (p : Z) : p ∈ D ↔ e.symm p ∈ M := by
    simpa only [e.apply_symm_apply] using
      (e.injective.mem_set_image : e (e.symm p) ∈ e '' M ↔ e.symm p ∈ M)
  have hEg : Nonempty (PairModel Z D (OriginalBD.geometricGenus Δ F z hz hf hs hd) m) :=
    ⟨⟨e.symm.trans E.homeomorph, fun p => (hD p).trans (E.mem_boundary_iff (e.symm p))⟩⟩
  exact hp Z hZ hCompact D _ m hEg

private theorem planar_finite_cut_core_and_area
    (hp : ∀ (Z : Set (OrbitSurface J)), Z ⊆ imageDomain J C → IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0)
    (hOne : Nat.card (ConnectedComponents (boundary J C)) = 1) :
    Nonempty (PairModel K B 0 (1 + k)) ∧
      ((Q).area univ).toReal = 2 * Real.pi * ((k : ℝ) - 1) ∧ 2 ≤ k := by
  obtain ⟨M, m, E, hM, _, hm, hχ, _⟩ := OriginalBD.geometricGenus_spec Δ F z hz hf hs hd
  have hg := planarCut_geometricGenus_eq_zero Δ F z hz hf hs hd hp
  have hχ' : (finiteCutBettiEuler Δ hf F hs hd z hz : ℝ) = 1 - (k : ℝ) := by
    rw [hχ, hg, hOne]
    push_cast
    ring
  have hPos : 0 < (Q).area univ := by
    change 0 < canonicalArea J C univ
    rw [canonicalArea_univ J C
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)]
    refine ((componentOrbitImage_open Δ F z).measure_pos (OrbitSurface.area J)
      ⟨OrbitSurface.projection J z, ⟨z, mem_connectedComponentIn hz, rfl⟩⟩).trans_le ?_
    exact measure_mono (image_mono subset_closure)
  have hGB := finiteCut_gauss_bonnet Δ hf F hs hd z hz
  rw [hχ'] at hGB
  have hReal := ENNReal.toReal_pos hPos.ne' (Q).finite_area
  change 0 < ((Q).area univ).toReal at hReal
  rw [hGB] at hReal
  have hk : (1 : ℝ) < k := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (by nlinarith [Real.pi_pos] : -2 * Real.pi ≤ 0) (sub_nonneg.mpr hn))) hReal
  have hm' : m = 1 + k := by rw [hm, hOne]
  refine ⟨?_, by linarith only [hGB], by exact_mod_cast hk⟩
  rw [← hM, ← hm', ← hg]
  exact ⟨E⟩

include hz hf hs hd in
/-- Apply ordinary planar capping to the original filled finite cut
using its actual depth pair and its labelled physical horocycles. -/
theorem planar_finite_cut_filled_disk
    (hCap : PlanarBoundaryCapping)
    (hp : ∀ (Z : Set (OrbitSurface J)), Z ⊆ imageDomain J C → IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0)
    (hOne : Nat.card (ConnectedComponents (boundary J C)) = 1) :
    Nonempty ((oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ
      ClosedParameterDisk 1) := by
  classical
  obtain ⟨⟨M⟩,_,_⟩ := planar_finite_cut_core_and_area Δ F z hz hf hs hd hp hOne
  let depth := min (finiteCutCoreDepth Δ F z hz) (fillCut / 2)
  have hDepth : 0 < depth := lt_min (finiteCutCoreDepth_pos Δ F z hz) (half_pos fillCut_pos)
  have hOld : depth ≤ finiteCutCoreDepth Δ F z hz := min_le_left _ _
  have hSmall : depth < fillCut := (min_le_right _ _).trans_lt (half_lt_self fillCut_pos)
  let U := imageDomain J C
  have hTail (c : ParabolicCuspClass J) : closure (cuspClassRegionAt J depth c) ⊆ U := by
    have hLe := hOld.trans (finiteCutDepthSupport_bounds Δ F z hz).2.1.le
    exact (closure_mono (classRegion_mono J depth (finiteCutDepthSupport Δ F z hz) hLe c)).trans
      ((finiteCut_depth_support_inside Δ F z hz c).trans (image_mono subset_closure))
  let D := fun c : ParabolicCuspClass J =>
    unitClosedCenterDisk J c (cuspDiskRadius depth) (cuspDiskRadius_pos depth)
      (cuspDiskRadius_strictMono hDepth hSmall)
  let Z := oldPoint J '' (U ∩ deepParabolicTruncation J depth)
  obtain ⟨hFill,hPairwise,hSeam⟩ := actual_filled_cap_glues_closed_depth_disks J U depth hDepth hSmall hTail
  let T := finiteCutDepthCore Δ F z hz hf hs hd depth
  let toZ : T → FilledPoint J := fun p => oldPoint J p.val.val
  have hToZ : IsEmbedding toZ := (oldPoint_isOpenEmbedding J).isEmbedding.comp
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hRange : range toZ = Z := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q.val.val,⟨q.val.property,q.property⟩,rfl⟩
    · rintro ⟨q,⟨hq,hcut⟩,rfl⟩
      exact ⟨⟨⟨q,hq⟩,hcut⟩,rfl⟩
  have hCompact := finiteCutDepthCore_compact Δ F z hz hf hs hd depth hDepth hOld
  let : CompactSpace T := isCompact_iff_compactSpace.mp hCompact
  have hZ : IsCompact Z := by rw [← hRange]; exact isCompact_range hToZ.continuous
  let eDepth := finiteCutDepthPairHomeomorph Δ F z hz hf hs hd depth hDepth hOld
  let eCore := eDepth.trans (hToZ.toHomeomorph.trans (Homeomorph.setCongr hRange))
  let BZ : Set Z := eCore.symm ⁻¹' B
  have hBz (p : K) : p ∈ B ↔ eCore p ∈ BZ := by simp [BZ]
  let eB := eCore.subtype hBz
  have hM : Nonempty (PairModel Z BZ 0 (1 + k)) :=
    ⟨⟨eCore.symm.trans M.homeomorph, fun p => M.mem_boundary_iff (eCore.symm p)⟩⟩
  let I := ConnectedComponents (boundary J C)
  have hI := Nat.card_eq_one_iff_unique.mp hOne
  let : Subsingleton I := hI.1
  let : Unique I := ⟨⟨Classical.choice hI.2⟩, fun _ => Subsingleton.elim _ _⟩
  let labels := Equiv.sumCongr (Equiv.ofUnique I Unit) (Equiv.refl (ParabolicCuspClass J))
  let lab := (componentsEquiv eB.symm).trans
    ((markedBoundaryComponents Δ F hs hd z hz hf).trans labels)
  let b := (markedCircleHomeomorph Δ F hs hd z hz hf).trans eB
  have hLab (i : markedIndex Δ F z) (u : AddCircle (markedPeriod Δ F hs hd z hz i)) :
      lab (ConnectedComponents.mk (b ⟨i,u⟩)) = labels i := by
    change labels (markedBoundaryComponents Δ F hs hd z hz hf
      (ConnectedComponents.mk (eB.symm (eB (markedCircleHomeomorph Δ F hs hd z hz hf ⟨i,u⟩))))) = _
    rw [eB.symm_apply_apply, markedBoundaryComponents_mk]
  let hcyc := fun c =>
    actualHorocycle J (cuspClassPrimitive J c).val (cuspClassFrame J c)
      (cuspClassShift J c) (cuspClassFrame_form J c) depth
  have hCycRange (c : ParabolicCuspClass J) :
      range (hcyc c) = frontier (cuspClassRegionAt J depth c) := by
    rw [cuspClassRegionAt_representative]
    exact (frontier_cuspRegion J (cuspClassPrimitive J c).val (cuspClassPrimitive J c).property
      (cuspClassFrame J c) (cuspClassShift J c) (cuspClassFrame_form J c) (cuspClassShift_ne_zero J c)
      depth hDepth (hSmall.trans_le fillCut_small)).symm
  have hVal (c : ParabolicCuspClass J) (u : AddCircle (cuspClassShift J c)) :
      (b ⟨.inr c,u⟩).val.val = oldPoint J (hcyc c u) := by
    change toZ (eDepth (coreNeck Δ F hs hd z hz hf c u)) = oldPoint J (hcyc c u)
    change oldPoint J (eDepth (coreNeck Δ F hs hd z hz hf c u)).val.val = _
    exact congrArg (fun q : T => oldPoint J q.val.val)
      (finiteCutDepthPairHomeomorph_horocycle Δ F z hz hf hs hd depth hDepth hOld c u)
  have hLabels (c : ParabolicCuspClass J) :
      Z ∩ range (D c) = (fun p : BZ => p.val.val) ''
        {p | lab (ConnectedComponents.mk p) = Sum.inr c} := by
    rw [hSeam c, ← hCycRange c]
    ext p
    constructor
    · rintro ⟨q,⟨u,rfl⟩,rfl⟩
      exact ⟨b ⟨.inr c,u⟩,hLab (.inr c) u,hVal c u⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨⟨i,u⟩,rfl⟩ := b.surjective q
      have hi : labels i = Sum.inr c := (hLab i u).symm.trans hq
      cases i with
      | inl j => cases hi
      | inr e =>
        have he : e = c := Sum.inr.inj hi
        subst e
        exact ⟨hcyc c u,mem_range_self u,(hVal c u).symm⟩
  let : Finite (ParabolicCuspClass J) := finite_finiteCutCuspClasses Δ F z hz hf
  rw [hFill]
  exact hCap (FilledPoint J) Z BZ (ParabolicCuspClass J) hZ hM lab D
    (fun c => unitClosedCenterDisk_isClosedEmbedding J c _ _ _)
    hPairwise
    (fun c => (hSeam c).trans (image_unitClosedCenterDisk_boundary J depth hDepth hSmall c).symm)
    hLabels

end FiniteCutPlanarity

private theorem planar_boundary_data_group_domain_congr
    (L J : Subgroup SL(2, ℝ)) [DiscreteTopology L] [IsCancelSMul L ℍ]
    [DiscreteTopology J] [IsCancelSMul J ℍ] (C C' : Set ℍ)
    (h : L = J) (h' : C = C') :
    ((∀ (Z : Set (OrbitSurface L)), Z ⊆ imageDomain L C → IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) ∧
      Nat.card (ConnectedComponents (boundary L C)) = 1) ↔
    ((∀ (Z : Set (OrbitSurface J)), Z ⊆ imageDomain J C' → IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) ∧
      Nat.card (ConnectedComponents (boundary J C')) = 1) := by
  cases h
  cases h'
  rfl

private theorem truncation_area_congr
    (L J : Subgroup SL(2, ℝ)) [DiscreteTopology L] [IsCancelSMul L ℍ]
    [DiscreteTopology J] [IsCancelSMul J ℍ] (C C' : Set ℍ)
    (h : L = J) (h' : C = C') :
    OrbitSurface.area L (imageDomain L C) = OrbitSurface.area J (imageDomain J C') := by
  cases h
  cases h'
  rfl

private theorem filled_cap_disk_group_domain_congr
    (L J : Subgroup SL(2, ℝ)) [DiscreteTopology L] [IsCancelSMul L ℍ]
    [DiscreteTopology J] [IsCancelSMul J ℍ] (D C : Set ℍ)
    (h : L = J) (h' : D = C) :
    Nonempty ((oldPoint L '' imageDomain L D ∪ AddedCenters L : Set (FilledPoint L)) ≃ₜ
      ClosedParameterDisk 1) ↔
    Nonempty ((oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ
      ClosedParameterDisk 1) := by
  cases h
  cases h'
  rfl

section OriginalWaist

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (c : Classes.Primitive Γ) (z : ℍ)
  (hz : OrbitSurface.projection Γ z ∉ Classes.trace Γ c)
  (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))

local notation "F" => (singleton c : Finset (Classes.Primitive Γ))
local notation "J" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "U" => imageDomain J C
local notation "T" => Classes.trace Γ c

include hz hs in
/-- The actual finite side is a literal geodesic cut of its finite-area
double, with the same universal-cover closure, SL group and inherited labels. -/
theorem actual_finite_planar_waist_cap_double
    (hInfinite : OrbitSurface.area Γ univ = ⊤)
    (hFin : OrbitSurface.area Γ (connectedComponentIn Tᶜ (OrbitSurface.projection Γ z)) ≠ ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) :
    ∃ (Δ : Subgroup SL(2, ℝ)) (dΔ : DiscreteTopology Δ) (fΔ : IsCancelSMul Δ ℍ),
      letI := dΔ
      letI := fΔ
      ∃ (H : Finset (Classes.Primitive Δ)) (hO : z ∈ cutOpen Δ H)
        (hΔ : OrbitSurface.area Δ univ ≠ ⊤)
        (hS : ∀ u ∈ H, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ u).axis)
          (Ico 0 (Classes.length Δ u)))
        (hD : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v)),
        pieceGroup Δ H z = J ∧ pieceDomain Δ H z = C ∧
        OriginalBD.geometricGenus Δ H z hO hΔ hS hD = 0 ∧
        (∀ (Z : Set (OrbitSurface (pieceGroup Δ H z))),
          Z ⊆ imageDomain (pieceGroup Δ H z) (pieceDomain Δ H z) → IsCompact Z →
          ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) ∧
        Nat.card (ConnectedComponents (boundary (pieceGroup Δ H z) (pieceDomain Δ H z))) = 1 := by
  classical
  let hCut := singleton_waist_cutOpen Γ c z hz
  have hSimple : ∀ d ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ d).axis)
      (Ico 0 (Classes.length Γ d)) := by
    intro d hd
    simpa only [Finset.mem_singleton.mp hd] using hs
  have hDis : ∀ d ∈ F, ∀ e ∈ F, d ≠ e → Disjoint (Classes.trace Γ d) (Classes.trace Γ e) := by
    intro d hd e he hne
    exact (hne ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp he).symm)).elim
  have hTrace : cutTrace Γ F = T := by ext p; simp [cutTrace]
  have hInv := pieceDomain_invariant Γ F z
  have hClosed := pieceDomain_closed Γ F z
  have hConv := pieceDomain_geodesicallyConvex Γ F z
  have hGeo := pieceDomain_locallyGeodesicBoundary Γ F hSimple hDis z hCut
  have hInt : z ∈ interior C :=
    (pieceDomain_interior_eq_component Γ F z hCut).symm ▸ mem_connectedComponentIn hCut
  have hCB := actual_cut_side_boundary_compact Γ F z hCut hSimple hDis
  have hFinU : OrbitSurface.area J U ≠ ⊤ := by
    rw [actual_cut_closed_component_area_eq Γ F z hCut, hTrace]
    exact hFin
  let U₀ := connectedComponentIn Tᶜ (OrbitSurface.projection Γ z)
  have hNull : OrbitSurface.area Γ T = 0 := by
    have h := actual_primitive_root_fibre_area_le Γ c 0
    simp only [Real.sinh_zero, mul_zero, ENNReal.ofReal_zero] at h
    exact le_antisymm ((measure_mono (fun p hp => (infDist_zero_of_mem hp).le)).trans h) bot_le
  have hOut : ∃ y ∈ Tᶜ, y ∉ U₀ := by
    by_contra! h
    have hCompl := (measure_mono (μ := OrbitSurface.area Γ) h).trans_lt hFin.lt_top
    have hTotal := (measure_union_le (μ := OrbitSurface.area Γ) T Tᶜ).trans_lt
      (ENNReal.add_lt_top.mpr ⟨by rw [hNull]; exact ENNReal.zero_lt_top, hCompl⟩)
    rw [union_compl_self, hInfinite] at hTotal
    exact (lt_irrefl _) hTotal
  obtain ⟨y,hy,hyU⟩ := hOut
  have hSep : U₀ ≠ connectedComponentIn Tᶜ y := fun he =>
    hyU (he.symm ▸ mem_connectedComponentIn hy)
  have hOldInj := actual_separating_waist_piece_ambient_injOn Γ c z hz hs y hy hSep
  have hPlanJ (Z : Set (OrbitSurface J)) (hZ : Z ⊆ U) (hK : IsCompact Z)
      (D : Set Z) (g m : ℕ) (E : Nonempty (PairModel Z D g m)) : g = 0 := by
    obtain ⟨P⟩ := E
    let f := ambientMap Γ F z
    let fz : Z → OrbitSurface Γ := fun p => f p
    have hfCont : Continuous fz := (ambientMap_continuous Γ F z).comp continuous_subtype_val
    have hfInj : Function.Injective fz := fun p q he =>
      Subtype.ext (hOldInj (hZ p.property) (hZ q.property) he)
    let : CompactSpace Z := isCompact_iff_compactSpace.mp hK
    let e := (hfCont.isClosedEmbedding hfInj).isEmbedding.toHomeomorph
    let D0 : Set (range fz) := e.symm ⁻¹' D
    exact hPlan (range fz) (isCompact_range hfCont) D0 g m
      ⟨⟨e.symm.trans P.homeomorph, fun p => P.mem_boundary_iff (e.symm p)⟩⟩
  obtain ⟨eCircle⟩ := actual_separating_waist_piece_boundary_circle Γ c z hz hs y hy hSep
  let e1 := eCircle.symm.trans WP.Critical.ShortConfiguration.loopCircleHomeomorphAddCircle
  have hOne : Nat.card (ConnectedComponents (boundary J C)) = 1 :=
    (Nat.card_congr (componentsEquiv e1)).trans Nat.card_unique
  let Δ := wallEvenSL J C z hInt
  let : DiscreteTopology Δ := wallEvenSL_discrete J C hInv hClosed hConv hGeo z hInt
  let : IsCancelSMul Δ ℍ := wallEvenSL_free J C hInv hClosed hConv hGeo z hInt
  let H := seamClasses J C hInv hClosed hConv hGeo z hInt hCB
  let hO := interior_subset_cutOpen J C hInv hClosed hConv hGeo z hInt hCB hInt
  let hS := seamClasses_simple J C hInv hClosed hConv hGeo z hInt hCB
  let hD := seamClasses_disjoint J C hInv hClosed hConv hGeo z hInt hCB
  have hΔ : OrbitSurface.area Δ univ ≠ ⊤ :=
    even_finite_area J C hInv hClosed hConv hGeo z hInt hFinU
  have hJ : pieceGroup Δ H z = J := pieceGroup_eq J C hInv hClosed hConv hGeo z hInt hCB
  have hC : pieceDomain Δ H z = C := pieceDomain_eq J C hInv hClosed hConv hGeo z hInt hCB
  obtain ⟨hPlanΔ,hOneΔ⟩ := (planar_boundary_data_group_domain_congr
    (pieceGroup Δ H z) J (pieceDomain Δ H z) C hJ hC).mpr ⟨hPlanJ,hOne⟩
  exact ⟨Δ,inferInstance,inferInstance,H,hO,hΔ,hS,hD,hJ,hC,
    planarCut_geometricGenus_eq_zero Δ H z hO hΔ hS hD hPlanΔ,hPlanΔ,hOneΔ⟩

include hz hs in
private theorem actual_finite_planar_waist_cap_model
    (hInfinite : OrbitSurface.area Γ univ = ⊤)
    (hFin : OrbitSurface.area Γ (connectedComponentIn Tᶜ (OrbitSurface.projection Γ z)) ≠ ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) :
    ((OrbitSurface.area Γ (connectedComponentIn Tᶜ (OrbitSurface.projection Γ z))).toReal =
      2 * Real.pi * ((Nat.card (ParabolicCuspClass J) : ℝ) - 1) ∧
      2 ≤ Nat.card (ParabolicCuspClass J)) ∧
    (PlanarBoundaryCapping →
      Nonempty ((oldPoint J '' U ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ
        ClosedParameterDisk 1)) := by
  obtain ⟨Δ,dΔ,fΔ,hOut⟩ := actual_finite_planar_waist_cap_double Γ c z hz hs hInfinite hFin hPlan
  let := dΔ
  let := fΔ
  obtain ⟨H,hO,hΔ,hS,hD,hJ,hC,_,hPlanΔ,hOneΔ⟩ := hOut
  let hCut := singleton_waist_cutOpen Γ c z hz
  have hTrace : cutTrace Γ F = T := by ext p; simp [cutTrace]
  obtain ⟨_,hArea,hCount⟩ := planar_finite_cut_core_and_area Δ H z hO hΔ hS hD hPlanΔ hOneΔ
  have hAreaD : canonicalArea (pieceGroup Δ H z) (pieceDomain Δ H z) univ =
      OrbitSurface.area Γ (connectedComponentIn Tᶜ (OrbitSurface.projection Γ z)) := by
    rw [canonicalArea_univ _ _ (pieceDomain_invariant Δ H z) (pieceDomain_closed Δ H z)]
    exact (truncation_area_congr (pieceGroup Δ H z) J (pieceDomain Δ H z) C hJ hC).trans
      ((actual_cut_closed_component_area_eq Γ F z hCut).trans (by rw [hTrace]))
  change (canonicalArea (pieceGroup Δ H z) (pieceDomain Δ H z) univ).toReal = _ at hArea
  rw [hAreaD] at hArea
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [hJ] using hArea
  · simpa only [hJ] using hCount
  · intro hCap
    exact (filled_cap_disk_group_domain_congr (pieceGroup Δ H z) J (pieceDomain Δ H z) C hJ hC).mp
      (planar_finite_cut_filled_disk Δ H z hO hΔ hS hD hCap hPlanΔ hOneΔ)

include hz hs in
/-- A genuine finite side in an original planar quotient has at least two
actual inherited parabolic cusp classes. The genus and number of
physical boundary components precede the area calculation. -/
theorem actual_finite_planar_waist_cap_area_and_cusp_count
    (hInfinite : OrbitSurface.area Γ univ = ⊤)
    (hFin : OrbitSurface.area Γ (connectedComponentIn Tᶜ (OrbitSurface.projection Γ z)) ≠ ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) :
    (OrbitSurface.area Γ (connectedComponentIn Tᶜ (OrbitSurface.projection Γ z))).toReal =
      2 * Real.pi * ((Nat.card (ParabolicCuspClass J) : ℝ) - 1) ∧
      2 ≤ Nat.card (ParabolicCuspClass J) := by
  exact (actual_finite_planar_waist_cap_model Γ c z hz hs hInfinite hFin hPlan).1

include hz hs in
/-- Filling the true cusps of a finite planar one-waist side gives a
disk, using only the ordinary marked planar boundary capping statement. -/
theorem actual_filled_finite_planar_waist_cap_disk
    (hCap : PlanarBoundaryCapping)
    (hInfinite : OrbitSurface.area Γ univ = ⊤)
    (hFin : OrbitSurface.area Γ (connectedComponentIn Tᶜ (OrbitSurface.projection Γ z)) ≠ ⊤)
    (hPlan : ∀ (Z : Set (OrbitSurface Γ)), IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0) :
    Nonempty ((oldPoint J '' U ∪ AddedCenters J : Set (FilledPoint J)) ≃ₜ ClosedParameterDisk 1) :=
  (actual_finite_planar_waist_cap_model Γ c z hz hs hInfinite hFin hPlan).2 hCap

end OriginalWaist

end WP.V5.Local.ConformalWitness.FiniteCuspCap
