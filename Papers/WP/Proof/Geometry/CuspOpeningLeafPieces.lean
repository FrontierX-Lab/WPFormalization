import Papers.WP.Proof.Geometry.CuspOpeningRetainedWedge
import Papers.WP.Proof.Geometry.CuspOpeningOldLipschitz

/-! Prescribed original values on the normalized leaf. The wedge
interpolation stays in the unit interval, its two ribs have the exact
old traces, and the actual whole cropped axis lies in a unit plateau. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar.ClassicalTargets

theorem opening_wedge_interpolation_mem_Icc {d x y : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hxy : x ∈ Icc (-wedgeWidth d y) 0) (hdy : d*y ≤ 1/4)
    (trace : ℝ → ℝ)
    (hOne : trace y ∈ Icc (0:ℝ) 1) (hTwo : trace (seamHeight d y) ∈ Icc (0:ℝ) 1) :
    wedgeInterpolation d trace x y ∈ Icc (0:ℝ) 1 := by
  let θ := -x / wedgeWidth d y
  have hW : 0 < wedgeWidth d y := (mul_pos hd (sq_pos_of_pos hy)).trans_le
    (wedgeWidth_bounds hd hy.le hdy).1
  have hθ : 0 ≤ θ := div_nonneg (neg_nonneg.mpr hxy.2) hW.le
  have hθ' : θ ≤ 1 := (div_le_one hW).mpr (by linarith only [hxy.1])
  have he : wedgeInterpolation d trace x y = (1-θ)*trace y + θ*trace (seamHeight d y) := by
    change trace y + θ*(trace (seamHeight d y)-trace y) = _
    ring
  rw [he]
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθ') hOne.1) (mul_nonneg hθ hTwo.1),?_⟩
  calc
    _ ≤ (1-θ)*1+θ*1 := add_le_add
      (mul_le_mul_of_nonneg_left hOne.2 (sub_nonneg.mpr hθ'))
      (mul_le_mul_of_nonneg_left hTwo.2 hθ)
    _ = _ := by ring

theorem old_opening_cusp_strip_periodic (Γ : Subgroup SL(2,ℝ)) (hΓ : openingMatrix 0 ∈ Γ)
    (φ : OrbitSurface Γ → ℝ) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x : ℝ => φ (OrbitSurface.projection Γ (openingRailPoint x y hy))) 1 := by
  intro x
  have hZ : openingMatrix 0 • openingRailPoint x y hy = openingRailPoint (x+1) y hy := by
    apply UpperHalfPlane.ext
    rw [openingMatrix_smul_coe]
    unfold openingMobius
    simp only [Complex.ofReal_zero,zero_add,zero_mul,div_one]
    apply Complex.ext <;> simp [openingRailPoint]
  change φ (OrbitSurface.projection Γ (openingRailPoint (x+1) y hy)) = _
  rw [←hZ]
  exact congrArg φ (OrbitSurface.projection_smul Γ ⟨openingMatrix 0,hΓ⟩ _)

/-- A high plateau on a single period of the actual old cusp is a
plateau on the entire old normalized horocycle. -/
theorem old_opening_cusp_strip_eq_one_all_x (Γ : Subgroup SL(2,ℝ)) (hΓ : openingMatrix 0 ∈ Γ)
    (φ : OrbitSurface Γ → ℝ) {y : ℝ} (hy : 0 < y)
    (hStrip : ∀ x ∈ Ico (0:ℝ) 1, φ (OrbitSurface.projection Γ (openingRailPoint x y hy)) = 1) :
    ∀ x : ℝ, φ (OrbitSurface.projection Γ (openingRailPoint x y hy)) = 1 := by
  intro x
  have hp := (old_opening_cusp_strip_periodic Γ hΓ φ hy).sub_zsmul_eq (x:=x) ⌊x⌋
  have he : φ (OrbitSurface.projection Γ (openingRailPoint (Int.fract x) y hy)) =
      φ (OrbitSurface.projection Γ (openingRailPoint x y hy)) := by
    simpa only [Int.fract,zsmul_eq_mul,mul_one] using hp
  exact he.symm.trans (hStrip _ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)

/-- The exact wedge cutoff prescribed below the old cutoff height, and
equal to one above it. The argument order is horizontal then height. -/
def originalOpeningWedgeCutoff (d Y : ℝ) (trace : ℝ → ℝ) (p : Plane) : ℝ :=
  if Y ≤ p.2 then 1 else wedgeInterpolation d trace p.1 p.2

theorem original_opening_wedge_cutoff_eq_interpolation
    {d Y : ℝ} (hd : 0 < d) (trace : ℝ → ℝ) (hTrace : ∀ y ≥ Y, trace y = 1)
    {p : Plane} (hp : 0 < p.2) (hdy : d*p.2 ≤ 1/4) :
    originalOpeningWedgeCutoff d Y trace p = wedgeInterpolation d trace p.1 p.2 := by
  by_cases h : Y ≤ p.2
  · have h' := h.trans (seamHeight_bounds hd hp.le hdy).1
    simp only [originalOpeningWedgeCutoff,ite_eq_left h,wedgeInterpolation,hTrace _ h,hTrace _ h',
      sub_self,mul_zero,add_zero]
  · exact ite_eq_right h

/-- Both seam traces of the cutoff on the real old quotient. This also
holds in the constant part above the cutoff height. -/
theorem original_opening_wedge_cutoff_seams (Γ : Subgroup SL(2,ℝ))
    (hΓ : openingMatrix 0 ∈ Γ) (φ : OrbitSurface Γ → ℝ) {d Y y : ℝ}
    (hd : 0 < d) (hy : 0 < y) (hdy : d*y ≤ 1/4)
    (hTrace : ∀ s ≥ Y, logOpeningTrace (oldQuotientRailTrace Γ φ) s = 1) :
    let t := logOpeningTrace (oldQuotientRailTrace Γ φ)
    let hy' := hy.trans_le (seamHeight_bounds hd hy.le hdy).1
    originalOpeningWedgeCutoff d Y t (0,y) = φ (OrbitSurface.projection Γ (openingRailPoint 0 y hy)) ∧
    originalOpeningWedgeCutoff d Y t (-wedgeWidth d y,y) =
      φ (OrbitSurface.projection Γ (openingRailPoint 1 (seamHeight d y) hy')) ∧
    openingMatrix d • openingRailPoint (-wedgeWidth d y) y hy =
      openingRailPoint 1 (seamHeight d y) hy' := by
  dsimp only
  rw [original_opening_wedge_cutoff_eq_interpolation hd _ hTrace hy hdy,
    original_opening_wedge_cutoff_eq_interpolation hd _ hTrace hy hdy]
  exact original_cutoff_matches_opening_seams Γ hΓ φ hd hy hdy

/-- Literal values on the normalized local union, read from the old
quotient on the old tile and from the cutoff on the added wedge. -/
def normalizedOpeningLeafCutoff (Γ : Subgroup SL(2,ℝ)) (φ : OrbitSurface Γ → ℝ)
    (d Y : ℝ) (p : Plane) : ℝ :=
  if 0 ≤ p.1 then originalRealLift Γ φ p
  else originalOpeningWedgeCutoff d Y (logOpeningTrace (oldQuotientRailTrace Γ φ)) p

/-- The original height gap supplies an actual open neighborhood of
the cropped boundary axis in the normalized coordinates. Its old and
new pieces are both already one. -/
theorem original_opening_leaf_plateau_near_axis (Γ : Subgroup SL(2,ℝ))
    (hΓ : openingMatrix 0 ∈ Γ) (φ : OrbitSurface Γ → ℝ) {d Y : ℝ} (hd : 0 < d)
    (hR : Y < openingRibHeight d)
    (hStrip : ∀ y ≥ Y, ∀ (hy : 0 < y), ∀ x ∈ Ico (0:ℝ) 1,
      φ (OrbitSurface.projection Γ (openingRailPoint x y hy)) = 1) :
    let U : Set ℍ := {z | Y < z.im}
    IsOpen U ∧
      (∀ z ∈ range (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)),
        z.re ∈ Icc (-1/(1+d)) 1 → z ∈ U) ∧
      ∀ z ∈ U, normalizedOpeningLeafCutoff Γ φ d Y (z.re,z.im) = 1 := by
  refine ⟨isOpen_lt continuous_const UpperHalfPlane.continuous_im,?_,?_⟩
  · intro z hz hx
    exact hR.trans_le (opening_axis_segment_above_rib hd z hz hx)
  · intro z hz
    have hy : Y ≤ z.im := le_of_lt (show Y < z.im from hz)
    unfold normalizedOpeningLeafCutoff
    split_ifs with hx
    · rw [old_opening_plane_lift_projection]
      exact old_opening_cusp_strip_eq_one_all_x Γ hΓ φ z.im_pos (hStrip z.im hy z.im_pos) z.re
    · exact ite_eq_left hy

/-- The closed normalized clipping of the near-zero wedge.
Ideal points may be in its Euclidean closure, and all actual
upper-plane pieces are taken at strictly positive height. -/
def openingClosedRetainedWedge (d : ℝ) : Set Plane :=
  {p | p.2 ∈ Icc 0 (openingAxisRadius d) ∧
    p.1 ∈ Icc (-wedgeWidth d p.2) 0 ∧
    (p.1-1/2)^2+p.2^2 ≤ openingAxisRadius d^2}

theorem isClosed_openingClosedRetainedWedge (d : ℝ) : IsClosed (openingClosedRetainedWedge d) := by
  have hw : Continuous (wedgeWidth d) := by unfold wedgeWidth; fun_prop
  exact (isClosed_Icc.preimage continuous_snd).inter
    (((isClosed_le (hw.comp continuous_snd).neg continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_le (show Continuous (fun p : Plane => (p.1-1/2)^2+p.2^2) by fun_prop)
        continuous_const))

theorem openingRetainedWedge_subset_closed (d : ℝ) :
    Prod.swap ⁻¹' openingRetainedWedge d ⊆ openingClosedRetainedWedge d := by
  intro p hp
  exact ⟨Ioo_subset_Icc_self hp.1.1,Ioo_subset_Icc_self hp.1.2,hp.2.le⟩

/-- The exact normalized wedge stays in the unit range on its whole
closed physical piece, including both rails and the clipped axis. -/
theorem original_opening_wedge_cutoff_on_closed_range
    (Γ : Subgroup SL(2,ℝ)) (φ : OrbitSurface Γ → ℝ)
    (hφ : ∀ q, φ q ∈ Icc (0:ℝ) 1)
    {d Y : ℝ} (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4)
    (p : Plane) (hp : p ∈ upperPlane ∩ openingClosedRetainedWedge d) :
    originalOpeningWedgeCutoff d Y (logOpeningTrace (oldQuotientRailTrace Γ φ)) p ∈ Icc (0:ℝ) 1 := by
  have hy : 0 < p.2 := hp.1
  have hdy : d*p.2 ≤ 1/4 := (mul_le_mul_of_nonneg_left hp.2.1.2 hd.le).trans hDR
  unfold originalOpeningWedgeCutoff
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · apply opening_wedge_interpolation_mem_Icc hd hy hp.2.2.1 hdy
    · rw [oldQuotientRailTrace_left Γ φ hy]
      exact hφ _
    · rw [oldQuotientRailTrace_left Γ φ (hy.trans_le (seamHeight_bounds hd hy.le hdy).1)]
      exact hφ _

/-- The literal normalized original cutoff is Lipschitz on each compact
piece of the closed clipped wedge. This is the remaining local analytic
input needed by the deck translate pasting theorem. -/
theorem original_opening_wedge_cutoff_on_closed_compact_lipschitz
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (φ : OrbitSurface Γ → ℝ) {M : NNReal} (hφ : LipschitzWith M φ)
    {d Y : ℝ} (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hTrace : ∀ y ≥ Y, logOpeningTrace (oldQuotientRailTrace Γ φ) y = 1)
    (K : Set Plane) (hK : IsCompact K) (hUp : K ⊆ upperPlane) :
    ∃ D : NNReal, LipschitzOnWith D
      (originalOpeningWedgeCutoff d Y (logOpeningTrace (oldQuotientRailTrace Γ φ)))
      (K ∩ openingClosedRetainedWedge d) := by
  by_cases hE : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hE continuous_snd.continuousOn
    let a := p.2
    let R := openingAxisRadius d
    let B := 2*d*R^2
    obtain ⟨D,hD⟩ := openingWedge_interpolation_lipschitzOn_box hd
      (show 0 < a from hUp hp) hDR B (oldQuotientRailTrace_lipschitz Γ hφ)
    have hy (q : Plane) (hq : q ∈ K ∩ openingClosedRetainedWedge d) :
        0 < q.2 ∧ d*q.2 ≤ 1/4 :=
      ⟨hUp hq.1,(mul_le_mul_of_nonneg_left hq.2.1.2 hd.le).trans hDR⟩
    have hBox (q : Plane) (hq : q ∈ K ∩ openingClosedRetainedWedge d) :
        q.swap ∈ Icc a R ×ˢ Icc (-B) B := by
      have hW := (wedgeWidth_bounds hd (hy q hq).1.le (hy q hq).2).2
      have hYR : q.2^2 ≤ R^2 := (sq_le_sq₀ (hy q hq).1.le (openingAxisRadius_pos hd).le).mpr
        hq.2.1.2
      have hw : wedgeWidth d q.2 ≤ B := hW.trans
        (mul_le_mul_of_nonneg_left hYR (by positivity))
      exact ⟨⟨hmin hq.1,hq.2.1.2⟩,
        (neg_le_neg hw).trans hq.2.2.1.1,hq.2.2.1.2.trans (by dsimp [B]; positivity)⟩
    refine ⟨D,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro q hq r hr
    rw [original_opening_wedge_cutoff_eq_interpolation hd _ hTrace (hy q hq).1 (hy q hq).2,
      original_opening_wedge_cutoff_eq_interpolation hd _ hTrace (hy r hr).1 (hy r hr).2]
    have h := hD.dist_le_mul (x:=q.swap) (hBox q hq) (y:=r.swap) (hBox r hr)
    have hDist : dist q.swap r.swap = dist q r := by
      rw [Prod.dist_eq,Prod.dist_eq]
      exact max_comm _ _
    rw [hDist] at h
    exact h
  · rw [not_nonempty_iff_eq_empty.mp hE,empty_inter]
    exact ⟨0,LipschitzOnWith.of_dist_le_mul (by simp)⟩

end WP.V5.CuspOpening
