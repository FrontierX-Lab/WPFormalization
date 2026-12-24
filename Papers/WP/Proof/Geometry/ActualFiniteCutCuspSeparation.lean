import Papers.WP.Proof.Geometry.ActualFiniteCutPrimitiveGeometry
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Papers.WP.Proof.Geometry.ActualClosedCuspTails

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial.AxisClassification

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

omit [DiscreteTopology Δ] in
/-- The real closed geodesic trace is the projection of its real compact period segment. -/
lemma trace_eq_projection_fundamentalSegment (c : Classes.Primitive Δ) :
    Classes.trace Δ c = OrbitSurface.projection Δ '' fundamentalSegment Δ c := by
  apply Subset.antisymm
  · rintro p ⟨x, ⟨t, rfl⟩, rfl⟩
    obtain ⟨r, n, hr, he⟩ := axis_period_reduction Δ c t
    refine ⟨_, ⟨r, ⟨hr.1, hr.2.le⟩, rfl⟩, ?_⟩
    rw [he, OrbitSurface.projection_smul]
  · rintro p ⟨x, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, mem_range_self t, rfl⟩

omit [DiscreteTopology Δ] in
/-- The finite actual multicurve is compact; no compactness of its ambient surface is used. -/
theorem cutTrace_compact (F : Finset (Classes.Primitive Δ)) : IsCompact (cutTrace Δ F) := by
  have he : cutTrace Δ F = ⋃ c ∈ F, OrbitSurface.projection Δ '' fundamentalSegment Δ c := by
    ext p
    simp only [cutTrace, mem_ofPred_eq, mem_iUnion]
    simp only [← trace_eq_projection_fundamentalSegment]
    constructor <;> rintro ⟨c, hc, hp⟩ <;> exact ⟨c, hc, hp⟩
  rw [he]
  exact F.finite_toSet.isCompact_biUnion fun c _ =>
    (fundamentalSegment_compact Δ c).image (OrbitSurface.continuous_projection Δ)

/-- One positive lower displacement bound holds at every point of every lifted cut. -/
theorem cut_uniform_displacement_gap (F : Finset (Classes.Primitive Δ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ upstairsCut Δ F, ∀ γ : Δ, γ ≠ 1 →
      ε ≤ dist x ((γ : SL(2, ℝ)) • x) := by
  have hInv : Invariant Δ (upstairsCut Δ F) := by
    intro γ x hx
    exact (upstairsCut_invariant Δ F γ x).mpr hx
  have hQ : imageDomain Δ (upstairsCut Δ F) = cutTrace Δ F := by
    change OrbitSurface.projection Δ '' (OrbitSurface.projection Δ ⁻¹' cutTrace Δ F) = _
    exact image_preimage_eq _ (OrbitSurface.projection_surjective Δ)
  exact exists_uniform_domain_displacement_gap Δ (upstairsCut Δ F) UpperHalfPlane.I hInv
    (hQ ▸ cutTrace_compact Δ F)

/-- A fixed depth, uniform over every nonidentity original deck element, avoids the cuts. -/
theorem exists_uniform_cut_cusp_depth (F : Finset (Classes.Primitive Δ)) :
    ∃ e : ℝ, 0 < e ∧ e < 1 / 4 ∧ ∀ γ : Δ, γ ≠ 1 →
      displacementRegion γ e ⊆ cutOpen Δ F := by
  obtain ⟨ε, hε, hgap⟩ := cut_uniform_displacement_gap Δ F
  refine ⟨min (ε / 4) (1 / 8), lt_min (by positivity) (by norm_num), ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · intro γ hγ x hx hcut
    have hg := hgap x hcut γ hγ
    have he := min_le_left (ε / 4) (1 / 8 : ℝ)
    change dist x ((γ : SL(2, ℝ)) • x) < 2 * min (ε / 4) (1 / 8) at hx
    linarith

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- A signed parabolic displacement set is a genuine connected open horoball. -/
lemma parabolic_displacement_preconnected (P A : SL(2, ℝ)) (q e : ℝ)
    (hq : q ≠ 0) (he : 0 < e)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) :
    IsPreconnected (displacementRegion A e) := by
  have hheight : 0 < |q| / (2 * Real.sinh e) :=
    div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  have hset : horoball q e = horizontalCoordinates.symm ''
      (univ ×ˢ Ioi (Real.log (|q| / (2 * Real.sinh e)))) := by
    ext x
    constructor
    · intro hx
      refine ⟨horizontalCoordinates x, ⟨mem_univ _, ?_⟩, horizontalCoordinates.symm_apply_apply x⟩
      exact (Real.log_lt_log_iff hheight x.im_pos).mpr hx
    · rintro ⟨p, ⟨_, hp⟩, rfl⟩
      change |q| / (2 * Real.sinh e) < Real.exp p.2
      exact (Real.log_lt_iff_lt_exp hheight).mp hp
  rw [displacementRegion_horoball P A q e he hform, hset]
  exact ((isPreconnected_univ.prod isPreconnected_Ioi).image _
    horizontalCoordinates.symm.continuous.continuousOn).image _
      (continuous_const_smul P).continuousOn

/-- The old actual orbit-midpoint construction supplies a small-mover point inside
any nonempty invariant convex domain, including the open cut component itself. -/
lemma exists_small_parabolic_displacement_in_convex (Γ : Subgroup SL(2, ℝ))
    [IsCancelSMul Γ ℍ] (D : Set ℍ) (hInv : Invariant Γ D)
    (hconv : GeodesicallyConvex D) (o : ℍ) (ho : o ∈ D)
    (γ : Γ) (hγ : γ ≠ 1) (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ D, dist x ((γ : SL(2, ℝ)) • x) < ε := by
  obtain ⟨P, s, hA⟩ := Axial.ParabolicDeformation.exists_unipotent_action_of_abs_trace_eq_two γ ht
  have hs : s ≠ 0 := by
    intro hs
    have hf := hA UpperHalfPlane.I
    rw [hs, unipotent_zero_action] at hf
    exact hγ (IsCancelSMul.eq_one_of_smul hf)
  let p : ℍ := P⁻¹ • o
  let Q : SL(2, ℝ) := P * unipotent p.re
  have hQa (x : ℍ) : (γ : SL(2, ℝ)) • (Q • x) = Q • (unipotent s • x) := by
    dsimp only [Q]
    rw [mul_smul, hA, mul_smul, unipotent_add_action, unipotent_add_action, add_comm s]
  let E := (fun x : ℍ => Q • x) ⁻¹' D
  have hzero : symmetricParabolicPoint 0 p.im p.im_pos ∈ E := by
    have hp : unipotent p.re • symmetricParabolicPoint 0 p.im p.im_pos = p := by
      apply UpperHalfPlane.ext_re_im <;>
        simp [unipotent_smul, symmetricParabolicPoint, UpperHalfPlane.vadd_re,
          UpperHalfPlane.vadd_im]
    change Q • symmetricParabolicPoint 0 p.im p.im_pos ∈ D
    dsimp only [Q]
    rw [mul_smul, hp]
    simpa only [p, smul_inv_smul] using ho
  have hplus : ∀ x ∈ E, unipotent s • x ∈ E := by
    intro x hx
    change Q • (unipotent s • x) ∈ D
    rw [← hQa]
    exact hInv γ (Q • x) hx
  have hminus : ∀ x ∈ E, unipotent (-s) • x ∈ E := by
    intro x hx
    have heq : (γ : SL(2, ℝ)) • (Q • (unipotent (-s) • x)) = Q • x := by
      rw [hQa, unipotent_add_action, add_neg_cancel, unipotent_zero_action]
    have heq' : Q • (unipotent (-s) • x) = γ⁻¹ • (Q • x) := by
      have hh := congrArg (fun w : ℍ => (γ : SL(2, ℝ))⁻¹ • w) heq
      simpa only [inv_smul_smul, Subgroup.smul_def, Subgroup.coe_inv] using hh
    change Q • (unipotent (-s) • x) ∈ D
    rw [heq']
    exact hInv γ⁻¹ (Q • x) hx
  obtain ⟨x, hx, hd⟩ := exists_small_unipotent_displacement_in_domain E
    (geodesicallyConvex_smul_preimage D hconv Q) p.im p.im_pos hzero s hs hplus hminus ε hε
  refine ⟨Q • x, hx, ?_⟩
  rwa [hQa, (isometry_smul ℍ Q).dist_eq]

/-- At one internally produced depth, every genuine piece parabolic has its entire
actual horoball inside this same U, not merely one selected cusp point. -/
theorem exists_uniform_piece_cusp_depth (F : Finset (Classes.Primitive Δ))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    ∃ e : ℝ, 0 < e ∧ e < 1 / 4 ∧ ∀ γ : pieceGroup Δ F z,
      γ ≠ 1 → |Matrix.trace (γ : SL(2, ℝ)).val| = 2 →
        (displacementRegion γ e).Nonempty ∧ displacementRegion γ e ⊆ cutComponent Δ F z := by
  obtain ⟨e, he, heq, havoid⟩ := exists_uniform_cut_cusp_depth Δ F
  refine ⟨e, he, heq, ?_⟩
  intro γ hγ ht
  obtain ⟨x, hx, hsmall⟩ := exists_small_parabolic_displacement_in_convex
    (pieceGroup Δ F z) (cutComponent Δ F z) (pieceComponent_invariant Δ F z)
    (cutComponent_geodesicallyConvex Δ F z) z (mem_cutComponent Δ F z hz) γ hγ ht (2 * e)
    (by positivity)
  have hreg : x ∈ displacementRegion γ e := hsmall
  have hne : (⟨γ.val, pieceGroup_le Δ F z γ.property⟩ : Δ) ≠ 1 := by
    intro h
    have hh : γ.val = 1 := congrArg (fun d : Δ => d.val) h
    exact hγ (Subtype.ext hh)
  have hsub := havoid ⟨γ.val, pieceGroup_le Δ F z γ.property⟩ hne
  obtain ⟨P, q, hform⟩ := exists_signed_unipotent_frame (γ : SL(2, ℝ)) ht
  have hq : q ≠ 0 := by
    intro hq
    have ha := signed_unipotent_action _ q hform UpperHalfPlane.I
    rw [hq, zero_vadd] at ha
    have hh : (γ : SL(2, ℝ)) • (P • UpperHalfPlane.I) = P • UpperHalfPlane.I := by
      have he := congrArg (fun w : ℍ => P • w) ha
      simpa [inFrame, mul_smul] using he
    exact hγ (IsCancelSMul.eq_one_of_smul hh)
  have hpc := parabolic_displacement_preconnected P γ q e hq he hform
  refine ⟨⟨x, hreg⟩, ?_⟩
  have hh := hpc.subset_connectedComponentIn hreg hsub
  exact hh.trans (by
    change cutComponent Δ F x ⊆ cutComponent Δ F z
    rw [← cutComponent_eq_of_mem Δ F z x hx])

end WP.Geometry.HyperbolicModel.FiniteCut
