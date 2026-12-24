import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialPeriodReturn
import Papers.WP.Proof.Local.CutTree.LiftedWallGeometry
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! On a genuine cuff lift each actual ideal tile contributes one convex
interval. Cutting the period at a genuine paired side puts the full
interval of each crossing tile into a unique translate of the period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.CutTree (axis_parameter_period_reduction)
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicModel.Axial.Classification

/-- A convex interval avoiding the period boundaries fits into
one whole translated open period, with a unique integer translate. -/
theorem actual_origin_axial_interval_unique_period_shift (J : Set ℝ)
    (hJ : Convex ℝ J) (hNe : J.Nonempty) (r L : ℝ) (hL : 0 < L)
    (hNo : ∀ k : ℤ, r + k*L ∉ J) :
    ∃! k : ℤ, ∀ t ∈ J, t + k*L ∈ Ioo r (r+L) := by
  obtain ⟨z,hz⟩ := hNe
  obtain ⟨w,k,hw,he⟩ := axis_parameter_period_reduction L (z-r) hL
  have hwPos : 0 < w := by
    by_contra hn
    have hzero : w = 0 := le_antisymm (le_of_not_gt hn) hw.1
    apply hNo k
    have hzEq : r + (k : ℝ)*L = z := by linarith
    exact hzEq.symm ▸ hz
  have hz₀ : r+(k : ℝ)*L < z := by linarith
  have hz₁ : z < r+((k+1 : ℤ) : ℝ)*L := by
    push_cast
    linarith only [he,hw.2]
  have hBand (t : ℝ) (ht : t ∈ J) :
      r+(k : ℝ)*L < t ∧ t < r+((k+1 : ℤ) : ℝ)*L := by
    constructor
    · by_contra hn
      apply hNo k
      exact hJ.segment_subset ht hz (by
        rw [segment_eq_uIcc, uIcc_of_le ((le_of_not_gt hn).trans hz₀.le)]
        exact ⟨le_of_not_gt hn,hz₀.le⟩)
    · by_contra hn
      apply hNo (k+1)
      exact hJ.segment_subset hz ht (by
        rw [segment_eq_uIcc, uIcc_of_le (hz₁.le.trans (le_of_not_gt hn))]
        exact ⟨hz₁.le,le_of_not_gt hn⟩)
  refine ⟨-k,fun t ht => ?_,fun j hj => ?_⟩
  · obtain ⟨h₀,h₁⟩ := hBand t ht
    constructor <;> push_cast
    · linarith
    · push_cast at h₁
      linarith
  · obtain ⟨hj₀,hj₁⟩ := hj z hz
    rcases lt_trichotomy j (-k) with h | h | h
    · have hjk : ((j : ℝ)+1) ≤ -(k : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
      have hm := mul_le_mul_of_nonneg_right hjk hL.le
      push_cast at hz₁
      exfalso
      linarith only [hz₁,hj₀,hm]
    · exact h
    · have hjk : -(k : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
      have hm := mul_le_mul_of_nonneg_right hjk hL.le
      exfalso
      linarith only [hz₀,hj₁,hm]

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Cell" => ActualOriginLiftedFanCell S i

/-- The exact parameters in the interior of a lifted tile along an
original axial geodesic form a genuine convex real interval. -/
theorem actual_origin_axial_tile_parameters_convex (B : SL(2, ℝ)) (t : Cell) :
    Convex ℝ {r : ℝ | klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i t)} := by
  let γ (r : ℝ) := B • axis r
  have hIso : Isometry γ := (isometry_smul ℍ B).comp isometry_axis
  have hT : Convex ℝ (interior (actualOriginLiftedFanTriangle S i t)) :=
    (convex_convexHull ℝ _).interior
  apply convex_iff_segment_subset.mpr
  intro s hs r hr u hu
  rw [segment_eq_uIcc] at hu
  apply hT.segment_subset hs hr
  apply metric_between_mem_klein_segment (γ s) (γ r) (γ u)
  simp only [hIso.dist_eq]
  apply dist_add_dist_eq_iff.mpr
  exact mem_segment_iff_wbtw.mp (by simpa only [segment_eq_uIcc] using hu)

private theorem actual_origin_lifted_tile_interior_nonempty (t : Cell) :
    (interior (actualOriginLiftedFanTriangle S i t)).Nonempty := by
  let a := actualOriginLiftedFanVertex S i t 0
  let b := actualOriginLiftedFanVertex S i t 1
  let c := actualOriginLiftedFanVertex S i t 2
  let q := (1/3 : ℝ) • a + (1/3 : ℝ) • b + (1/3 : ℝ) • c
  have h := (actual_origin_lifted_fan_vertex_geometry S i t).2
  change 0 < orient a b c at h
  refine ⟨q,(ideal_triangle_interior_iff_chord_signs _ _ _ _ h).mpr ?_⟩
  have h₁ : orient a b q = (1/3)*orient a b c := by
    simp only [q,orient,cross,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have h₂ : orient b c q = (1/3)*orient a b c := by
    simp only [q,orient,cross,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have h₃ : orient c a q = (1/3)*orient a b c := by
    simp only [q,orient,cross,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [h₁,h₂,h₃]
  exact ⟨by positivity,by positivity,by positivity⟩

/-- At an actual side crossing the cuff is outside every lifted tile's
interior, including interiors of tiles other than the explicit side owner. -/
theorem actual_origin_axial_side_crossing_not_in_any_interior
    (B : SL(2, ℝ)) (s : ActualOriginLiftedDirectedSide S i) (r : ℝ)
    (hs : ActualOriginAxialSideCrosses S i B s r) (t : Cell) :
    klein (B • axis r) ∉ interior (actualOriginLiftedFanTriangle S i t) := by
  let q := klein (B • axis r)
  let v := actualOriginLiftedFanVertex S i s.1
  have hv := (actual_origin_lifted_fan_vertex_geometry S i s.1).2
  have hC : Convex ℝ (actualOriginLiftedFanTriangle S i s.1) := convex_convexHull ℝ _
  have hSeg : q ∈ segment ℝ (v s.2) (v (s.2+1)) :=
    openSegment_subset_segment ℝ _ _ hs
  have hV (k : Fin 3) : v k ∈ actualOriginLiftedFanTriangle S i s.1 := by
    change v k ∈ convexHull ℝ ({v 0,v 1,v 2} : Set ℂ)
    apply subset_convexHull ℝ
    fin_cases k <;> simp
  have hQ := hC.segment_subset (hV s.2) (hV (s.2+1)) hSeg
  by_cases hEq : s.1 = t
  · intro ht
    rw [←hEq] at ht
    have hPos := (ideal_triangle_interior_iff_chord_signs _ _ _ _ hv).mp ht
    have hz : orient (v s.2) (v (s.2+1)) q = 0 :=
      WP.Geometry.RetainedSides.orient_zero_of_mem_same_segment _ _ _ _
        (right_mem_segment ℝ _ _) hSeg
    obtain ⟨_,k⟩ := s
    fin_cases k
    · exact hPos.1.ne' hz
    · exact hPos.2.1.ne' hz
    · exact hPos.2.2.ne' hz
  · have hDis := (actual_origin_lifted_fan_interiors_pairwise S i hEq).closure_left
      isOpen_interior
    have hClosure := hC.closure_interior_eq_closure_of_nonempty_interior
      (actual_origin_lifted_tile_interior_nonempty S i s.1)
    rw [hClosure] at hDis
    exact fun ht => Set.disjoint_left.mp hDis (subset_closure hQ) ht

/-- The true crossing events are periodic as a set of times on the
actual primitive cuff, by exact deck transport of the physical sides. -/
theorem actual_origin_axial_crossing_times_periodic
    (γ : S.lift.group) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    Function.Periodic
      (fun r => ∃ s, ActualOriginAxialSideCrosses S i (Classification.conjugator _ hγ) s r)
      (translationLength (γ : SL(2, ℝ))) := by
  intro r
  apply propext
  constructor
  · rintro ⟨s,hs⟩
    let t := actualOriginAxialMovedSide S i γ⁻¹ s
    refine ⟨t,(actual_origin_axial_crossing_deck_period S i γ hγ t r).mpr ?_⟩
    have he : actualOriginAxialMovedSide S i γ t = s := by
      rcases s with ⟨⟨a,b⟩,c⟩
      simp only [t,actualOriginAxialMovedSide,mul_inv_cancel_left]
    rwa [he]
  · rintro ⟨s,hs⟩
    exact ⟨actualOriginAxialMovedSide S i γ s,
      (actual_origin_axial_crossing_deck_period S i γ hγ s r).mp hs⟩

/-- Start the period at a true side crossing. The whole nonempty
intersection interval of any actual tile then belongs to exactly one
integer translate of the original open cuff period. -/
theorem actual_origin_axial_tile_unique_open_period
    (γ : S.lift.group) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (r : ℝ) (s : ActualOriginLiftedDirectedSide S i)
    (hs : ActualOriginAxialSideCrosses S i (Classification.conjugator _ hγ) s r)
    (t : Cell) (hNe : ∃ w,
      klein (Classification.conjugator _ hγ • axis w) ∈
        interior (actualOriginLiftedFanTriangle S i t)) :
    let B := Classification.conjugator _ hγ
    let L := translationLength (γ : SL(2, ℝ))
    ∃! k : ℤ, ∀ w, klein (B • axis w) ∈ interior (actualOriginLiftedFanTriangle S i t) →
      w + k*L ∈ Ioo r (r+L) := by
  intro B L
  let J := {w : ℝ | klein (B • axis w) ∈ interior (actualOriginLiftedFanTriangle S i t)}
  apply actual_origin_axial_interval_unique_period_shift J
    (actual_origin_axial_tile_parameters_convex S i B t) hNe r L (translationLength_pos _ hγ)
  intro k
  have hper := ((actual_origin_axial_crossing_times_periodic S i γ hγ).zsmul k) r
  rw [zsmul_eq_mul] at hper
  have hHit : ∃ s, ActualOriginAxialSideCrosses S i B s (r+k*L) :=
    hper.symm ▸ ⟨s,hs⟩
  obtain ⟨s,hs⟩ := hHit
  exact actual_origin_axial_side_crossing_not_in_any_interior S i B s (r+k*L) hs t

end WP.V5.Brownian.BC
