import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryMetricTube
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualCallerRadialSign
import Papers.WP.Proof.Geometry.KleinSegmentDistance
import Papers.WP.Proof.Geometry.QuotientTubeDistance
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.CompactAnnulusFrontier
import Papers.WP.Proof.External.ArbitraryQuotientEssentialAnnulus
import Papers.WP.Proof.External.ArbitraryQuotientNullJordanDisk

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CollarInjectivity
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

private theorem continuous_chord_meets_frontier {Y : Type*} [TopologicalSpace Y]
    (g : ↑unitInterval → Y) (hg : Continuous g) {K : Set Y} (hK : IsClosed K)
    (hu : g 0 ∈ interior K) (hv : g 1 ∉ K) : ∃ t, g t ∈ frontier K := by
  by_contra! h
  have hSub : range g ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨t, rfl⟩
    by_cases ht : g t ∈ K
    · left
      by_contra ht'
      exact h t ⟨subset_closure ht, ht'⟩
    · exact Or.inr ht
  have hDisjoint : Disjoint (interior K) Kᶜ :=
    disjoint_compl_right.mono_left interior_subset
  rcases (isPreconnected_range hg).subset_or_subset isOpen_interior hK.isOpen_compl hDisjoint hSub with hi | ho
  · exact hv (interior_subset (hi (mem_range_self 1)))
  · exact ho (mem_range_self 0) (interior_subset hu)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
private theorem exists_cut_wall_opposite_radial (x : ℍ) (hx : x ∉ C) :
    ∃ (c : Classes.Primitive Δ), c ∈ F ∧ ∃ (δ : Δ) (σ : ℝ),
      (σ = 1 ∨ σ = -1) ∧
      0 < σ * (actualCutLiftFermiChart Δ c δ x).1 ∧
      ∀ y ∈ C, σ * (actualCutLiftFermiChart Δ c δ y).1 ≤ 0 := by
  let chord (t : unitInterval) := kleinSegment z x t
  have hChord : Continuous chord :=
    (continuous_kleinSegment z).comp (continuous_const.prodMk continuous_id)
  have hzComp : z ∈ cutComponent Δ F z := mem_connectedComponentIn hz
  have hzInt : z ∈ interior C := component_subset_interior_domain Δ F z hzComp
  have hChord0 : chord 0 = z := kleinSegment_zero z x
  have hChord1 : chord 1 = x := kleinSegment_one z x
  obtain ⟨t, ht⟩ := continuous_chord_meets_frontier chord hChord
    (pieceDomain_closed Δ F z) (hChord0.symm ▸ hzInt) (hChord1.symm ▸ hx)
  have ht0 : 0 < t.val := by
    apply lt_of_le_of_ne t.property.1
    intro he
    have htt : t = 0 := Subtype.ext he.symm
    rw [htt, hChord0] at ht
    exact ht.2 hzInt
  have ht1 : t.val < 1 := by
    apply lt_of_le_of_ne t.property.2
    intro he
    have htt : t = 1 := Subtype.ext he
    rw [htt, hChord1] at ht
    exact hx ((pieceDomain_closed Δ F z).frontier_subset ht)
  have hCut : chord t ∈ upstairsCut Δ F := pieceDomain_frontier_subset_cut Δ F z hz ht
  obtain ⟨L, hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hCut)
  obtain ⟨hLF, hOn⟩ := mem_iUnion.mp hL
  obtain ⟨c, hc, δ, rfl⟩ := hLF
  let P := liftFrame Δ c δ
  let g (y : ℍ) := boundaryAxisAffine P (klein y)
  let e := actualCutLiftFermiChart Δ c δ
  let radial (y : ℍ) := (e y).1
  have hEquiv (y : ℍ) : g y = 0 ↔ radial y = 0 :=
    (boundaryAxisAffine_zero_iff P y).trans
      ((axisLift_eq_normalized Δ c δ) ▸ (actualCutLiftFermiChart_zero_iff Δ c δ y).symm)
  have hgz : g z ≠ 0 := component_lineForm_ne_zero Δ F z c hc δ z hzComp
  have htOn : g (chord t) = 0 := (boundaryAxisAffine_zero_iff P _).mpr
    ((axisLift_eq_normalized Δ c δ).subset hOn)
  have hLin : (1 - t.val) * g z + t.val * g x = 0 := by
    change boundaryAxisAffine P (klein (kleinSegment z x t)) = 0 at htOn
    rw [klein_kleinSegment, cut_affine_combo _ _ _ _ _ (by ring)] at htOn
    exact htOn
  have hOpp : (g z < 0 ∧ 0 < g x) ∨ (0 < g z ∧ g x < 0) := by
    rcases lt_or_gt_of_ne hgz with h | h
    · left
      refine ⟨h, lt_of_not_ge ?_⟩
      intro hn
      have hz' := mul_neg_of_pos_of_neg (sub_pos.mpr ht1) h
      have hx' := mul_nonpos_of_nonneg_of_nonpos ht0.le hn
      linarith only [hLin, hz', hx']
    · right
      refine ⟨h, lt_of_not_ge ?_⟩
      intro hn
      have hz' := mul_pos (sub_pos.mpr ht1) h
      have hx' := mul_nonneg ht0.le hn
      linarith only [hLin, hz', hx']
  have hNotSame : ¬ ((0 < g z ∧ 0 < g x) ∨ (g z < 0 ∧ g x < 0)) := by
    intro h
    rcases hOpp with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      rcases h with ⟨hc,hd⟩ | ⟨hc,hd⟩ <;> linarith only [ha,hb,hc,hd]
  have hgx : g x ≠ 0 := hOpp.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hRz := fun h => hgz ((hEquiv z).mpr h)
  have hRx := fun h => hgx ((hEquiv x).mpr h)
  have hSameSign (U : Set (ℝ × ℝ)) (hU : IsPreconnected U)
      (hZero : ∀ u ∈ U, u.1 ≠ 0) : ¬ (e z ∈ U ∧ e x ∈ U) := by
    rintro ⟨hz', hx'⟩
    let V := e.symm '' U
    have hV : IsPreconnected V := hU.image _ e.symm.continuous.continuousOn
    have hCont : Continuous g := (boundaryAxisAffine P).continuous.comp continuous_klein
    have hNonzero : ∀ u ∈ V, g u ≠ 0 := by
      rintro _ ⟨u, hu, rfl⟩ hg
      have he := (hEquiv (e.symm u)).mp hg
      change (e (e.symm u)).1 = 0 at he
      rw [e.apply_symm_apply] at he
      exact hZero u hu he
    exact hNotSame (same_strict_sign hV g hCont.continuousOn hNonzero z x
      ⟨e z, hz', e.symm_apply_apply z⟩ ⟨e x, hx', e.symm_apply_apply x⟩)
  rcases lt_or_gt_of_ne hRz with hneg | hpos
  · have hPlus : 0 < radial x := by
      rcases lt_or_gt_of_ne hRx with hxneg | hxpos
      · exact False.elim (hSameSign (Iio 0 ×ˢ univ) (isPreconnected_Iio.prod isPreconnected_univ)
          (fun _ h => h.1.ne) ⟨⟨hneg, mem_univ _⟩, ⟨hxneg, mem_univ _⟩⟩)
      · exact hxpos
    exact ⟨c, hc, δ, 1, Or.inl rfl, by simpa only [one_mul] using hPlus,
      fun y hy => by simpa only [one_mul] using actual_closed_caller_radial_nonpos Δ F z c hc δ z hzComp hneg y hy⟩
  · have hMinus : radial x < 0 := by
      rcases lt_or_gt_of_ne hRx with hxneg | hxpos
      · exact hxneg
      · exact False.elim (hSameSign (Ioi 0 ×ˢ univ) (isPreconnected_Ioi.prod isPreconnected_univ)
          (fun _ h => h.1.ne') ⟨⟨hpos, mem_univ _⟩, ⟨hxpos, mem_univ _⟩⟩)
    exact ⟨c, hc, δ, -1, Or.inr rfl, by simpa only [neg_one_mul, neg_pos] using hMinus,
      fun y hy => by simpa only [neg_one_mul, neg_nonpos] using
        actual_closed_caller_radial_nonneg Δ F z c hc δ z hzComp hpos y hy⟩

include hz in
/-- Every exterior point of the actual cut admits a continuous path
which stays exterior and escapes by actual distance to the cut. -/
theorem exists_cut_exterior_path (x : OrbitSurface Γ) (hx : x ∉ imageDomain Γ C) :
    ∃ p : C(ℝ, OrbitSurface Γ), p 0 = x ∧
      (∀ t, p t ∉ imageDomain Γ C) ∧
      ∀ t, |t| ≤ infDist (p t) (imageDomain Γ C) := by
  obtain ⟨x', hx'⟩ := OrbitSurface.projection_surjective Γ x
  have hxC : x' ∉ C := fun h => hx ⟨x', h, hx'⟩
  obtain ⟨c, hc, δ, σ, hσ, hStart, hSide⟩ := exists_cut_wall_opposite_radial Δ F z hz x' hxC
  let e := actualCutLiftFermiChart Δ c δ
  let radial (q : ℍ) := (e q).1
  let L := axisLift Δ c δ
  let q (t : ℝ) := e.symm (radial x' + σ * |t|, (e x').2)
  have hq : Continuous q := e.symm.continuous.comp
    ((continuous_const.add (continuous_const.mul continuous_abs)).prodMk continuous_const)
  have hσ₂ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσAbs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr (t : ℝ) : σ * radial (q t) = σ * radial x' + |t| := by
    change σ * (e (e.symm (radial x' + σ * |t|, (e x').2))).1 = _
    rw [e.apply_symm_apply]
    change σ * (radial x' + σ * |t|) = _
    rw [mul_add, ← mul_assoc, hσ₂, one_mul]
  have hPos (t : ℝ) : 0 < σ * radial (q t) := by
    rw [hr]
    exact add_pos_of_pos_of_nonneg hStart (abs_nonneg _)
  have hq0 : q 0 = x' := by
    change e.symm (radial x' + σ * |(0 : ℝ)|, (e x').2) = x'
    rw [abs_zero, mul_zero, add_zero]
    exact e.symm_apply_apply x'
  let p : C(ℝ, OrbitSurface Γ) := ⟨π ∘ q, (OrbitSurface.continuous_projection Γ).comp hq⟩
  refine ⟨p, (congrArg π hq0).trans hx', ?_, ?_⟩
  · intro t ht
    have he : q t ∈ π ⁻¹' imageDomain Γ C := ht
    rw [preimage_imageDomain Γ C (pieceDomain_invariant Δ F z)] at he
    exact (hPos t).not_ge (hSide _ he)
  · intro t
    have hCne : Set.Nonempty C := ⟨z, subset_closure (mem_connectedComponentIn hz)⟩
    change |t| ≤ infDist (π (q t)) (π '' C)
    rw [OrbitSurface.infDist_projection_image_eq Γ C hCne (pieceDomain_invariant Δ F z)]
    apply (Metric.le_infDist hCne).mpr
    intro y hy
    let chord (s : unitInterval) := kleinSegment y (q t) s
    have hChord : Continuous chord :=
      (continuous_kleinSegment y).comp (continuous_const.prodMk continuous_id)
    let v (u : ℍ) := σ * radial u
    have hv : Continuous v := continuous_const.mul (continuous_fst.comp e.continuous)
    have h0 : (0 : ℝ) ∈ Icc (v y) (v (q t)) := ⟨hSide y hy, (hPos t).le⟩
    have hyRange : y ∈ range chord := ⟨0, kleinSegment_zero y (q t)⟩
    have hqRange : q t ∈ range chord := ⟨1, kleinSegment_one y (q t)⟩
    obtain ⟨u, ⟨s, rfl⟩, hu⟩ := (isPreconnected_range hChord).intermediate_value
      hyRange hqRange hv.continuousOn h0
    have hzWall : chord s ∈ L := (actualCutLiftFermiChart_zero_iff Δ c δ _).mp
      ((mul_eq_zero.mp hu).resolve_left (fun he => by rw [he, zero_mul] at hσ₂; norm_num at hσ₂))
    have hGeo : klein (chord s) ∈ segment ℝ (klein y) (klein (q t)) := by
      change klein (kleinSegment y (q t) s) ∈ segment ℝ (klein y) (klein (q t))
      rw [klein_kleinSegment]
      exact ⟨1-s.val, s.val, sub_nonneg.mpr s.property.2, s.property.1, by ring, rfl⟩
    have hDist := dist_add_dist_of_mem_klein_segment y (q t) (chord s) hGeo
    calc
      |t| ≤ σ * radial (q t) := by rw [hr]; linarith only [hStart]
      _ ≤ |σ * radial (q t)| := le_abs_self _
      _ = |radial (q t)| := by rw [abs_mul, hσAbs, one_mul]
      _ = infDist (q t) L := (actual_lift_distance_Fermi Δ c δ (q t)).symm
      _ ≤ dist (q t) (chord s) := Metric.infDist_le_dist_of_mem hzWall
      _ ≤ dist (q t) y := by
        rw [dist_comm (q t) (chord s), dist_comm (q t) y]
        have hn : 0 ≤ dist y (chord s) := dist_nonneg
        linarith only [hDist, hn]

include hz in
/-- A compact carrier whose frontier is inside the actual cut also stays
inside it. An exterior crossing of its frontier would join that point
to an escaping path in the same ambient orbit surface. -/
theorem compact_carrier_subset_cut_interior
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K)
    (hFront : frontier K ⊆ interior (imageDomain Γ C)) :
    K ⊆ interior (imageDomain Γ C) := by
  have hInside : K ⊆ imageDomain Γ C := by
    intro x hx
    by_contra hx'
    have hxInt : x ∈ interior K := by
      by_contra hn
      exact hx' (interior_subset (hFront ⟨subset_closure hx, hn⟩))
    obtain ⟨p, hp, hAvoid, hEscape⟩ := exists_cut_exterior_path Δ F z hz x hx'
    obtain ⟨b, hb⟩ := (hK.image (Metric.continuous_infDist_pt (imageDomain Γ C))).bddAbove
    let a := b + 1
    have hNo : p a ∉ K := by
      intro ha
      have hBound : infDist (p a) (imageDomain Γ C) ≤ b :=
        hb (mem_image_of_mem (fun y => infDist y (imageDomain Γ C)) ha)
      have he := (le_abs_self a).trans ((hEscape a).trans hBound)
      dsimp [a] at he
      linarith only [he]
    let g (t : unitInterval) := p (t.val * a)
    have hg : Continuous g := p.continuous.comp (continuous_subtype_val.mul continuous_const)
    have h0 : g 0 ∈ interior K := by
      change p (0 * a) ∈ interior K
      rw [zero_mul, hp]
      exact hxInt
    have h1 : g 1 ∉ K := by
      change p (1 * a) ∉ K
      simpa only [one_mul] using hNo
    obtain ⟨t, ht⟩ := continuous_chord_meets_frontier g hg hK.isClosed h0 h1
    exact hAvoid (t.val * a) (interior_subset (hFront ht))
  intro x hx
  by_cases h : x ∈ interior K
  · exact interior_mono hInside h
  · exact hFront ⟨subset_closure hx, h⟩

include hz in
/-- Disjoint essential circles in the actual cut interior cobound an
embedded compact annulus in that same interior. -/
theorem exists_annulus_between_disjoint_contours_in_cut_interior
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hfI : f.trace ⊆ interior (imageDomain Γ C))
    (hgI : g.trace ⊆ interior (imageDomain Γ C)) (hne : basedClass f ≠ 1)
    (hHom : f.UnorientedFreelyHomotopic g) (hDis : Disjoint f.trace g.trace) :
    ∃ A : AnnulusBetween f g, range A.map ⊆ interior (imageDomain Γ C) := by
  obtain ⟨A⟩ := WP.V5.Local.ConformalWitness.OrdinaryEssentialAnnulus.essential_annulus Γ f g
    hf hg hne hHom hDis
  refine ⟨A, compact_carrier_subset_cut_interior Δ F z hz _
    (isCompact_range A.map.continuous) ?_⟩
  exact (compact_annulus_frontier Γ f g A).2.trans (union_subset hfI hgI)

include hz in
/-- A simple null circle in the actual cut interior bounds an embedded
compact disk in that same interior. -/
theorem exists_disk_bounded_by_null_contour_in_cut_interior
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (hfI : f.trace ⊆ interior (imageDomain Γ C)) (hNull : basedClass f = 1) :
    ∃ E : DiskBoundedBy f, range E.map ⊆ interior (imageDomain Γ C) := by
  obtain ⟨E⟩ := WP.V5.Local.ConformalWitness.OrdinaryNullJordan.null_simple_disk Γ f hf hNull
  let : CompactSpace ClosedDisk := by unfold ClosedDisk; infer_instance
  exact ⟨E, compact_carrier_subset_cut_interior Δ F z hz _
    (isCompact_range E.map.continuous) (E.frontier_eq.symm ▸ hfI)⟩

end WP.Spectral.RelativeGeodesic
