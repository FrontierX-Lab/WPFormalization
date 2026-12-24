import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicBorderClosing
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiLipschitz

/-! The actual local Fermi chart at an inward strip seam. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace WP.Spectral.RelativeGeodesic

open Set Metric Filter _root_.Topology
open scoped UpperHalfPlane MatrixGroups NNReal
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.CollarInflation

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
local notation "i" k:max => boundaryComponentLift Δ F hs hd z hz k
local notation "fermi" k:max => actualCutLiftFermiChart Δ (i k).val.1.val (i k).val.2
local notation "ell" k:max => finiteCutBoundaryPeriod Δ F hs hd z hz k
local notation "width" k:max => Real.arsinh (1 / Real.sinh (ell k / 2))
local notation "cuff" k:max => closingCuff Δ F hs hd z hz k

/-- The local open chart uses a prescribed Fermi lift of the physical
point. Its image can be shrunk to any prescribed relative neighborhood. -/
theorem finiteCut_local_fermi_coordinates_at_lift_lipschitz (k : K) (p : ℝ × ℝ) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hpSign : 0 < σ * p.1) (hp : |p.1| < width k)
    {x : X} (hpx : OrbitSurface.projection Γ ((fermi k).symm p) = x.val)
    (hxInterior : x ∈ relativeInterior Γ Y) (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (U : Set (ℝ × ℝ)) (hpU : p ∈ U) (chart : U → X),
      IsOpen U ∧ IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart ⟨p, hpU⟩ = x ∧
      (∀ q : U,
        (chart q).val = OrbitSurface.projection Γ ((fermi k).symm q.val) ∧
        infDist (chart q).val (cuff k) = σ * q.val.1) ∧
      ∃ L : ℝ≥0, LipschitzWith L chart := by
  let π := OrbitSurface.projection Γ
  let e := fermi k
  change π (e.symm p) = x.val at hpx
  obtain ⟨ρ, hρ, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ (e.symm p)
  let L := π ∘ e.symm
  have hL : Continuous L := (OrbitSurface.continuous_projection Γ).comp e.symm.continuous
  obtain ⟨W', hW', hPre⟩ := isOpen_induced_iff (f := (Subtype.val : X → OrbitSurface Γ))
    |>.mp hW
  let U := (e.symm ⁻¹' ball (e.symm p) ρ ∩ L ⁻¹' (interior (imageDomain Γ Y) ∩ W')) ∩
    ({v : ℝ × ℝ | 0 < σ * v.1} ∩ {v : ℝ × ℝ | |v.1| < width k})
  have hU : IsOpen U :=
    ((isOpen_ball.preimage e.symm.continuous).inter ((isOpen_interior.inter hW').preimage hL)).inter
      ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
        (isOpen_lt continuous_fst.abs continuous_const))
  have hpU : p ∈ U := by
    have hpY : L p ∈ interior (imageDomain Γ Y) := by
      change π (e.symm p) ∈ interior (imageDomain Γ Y)
      rw [hpx]
      exact hxInterior
    have hpW : L p ∈ W' := by
      change π (e.symm p) ∈ W'
      rw [hpx]
      exact (show x ∈ Subtype.val ⁻¹' W' from by rwa [hPre])
    exact ⟨⟨mem_ball_self hρ, hpY, hpW⟩, hpSign, hp⟩
  let E (q : U) : X := ⟨L q.val, interior_subset q.property.1.2.1⟩
  have hE : Continuous E := (hL.comp continuous_subtype_val).subtype_mk _
  have hInj : Function.Injective E := by
    intro q q' he
    have hpairs : (⟨e.symm q.val, q.property.1.1⟩ : ball (e.symm p) ρ) =
        ⟨e.symm q'.val, q'.property.1.1⟩ := hIso.injective (congrArg Subtype.val he)
    exact Subtype.ext (e.symm.injective (congrArg Subtype.val hpairs))
  have hπOpen : IsOpenMap π := by
    intro S hS
    rw [Metric.isOpen_iff]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨d, hd, hBall⟩ := Metric.isOpen_iff.mp hS q hq
    refine ⟨d, hd, ?_⟩
    rw [← OrbitSurface.image_ball_projection Γ]
    exact image_mono hBall
  have hOpenAmb : IsOpenMap (fun q : U => L q.val) :=
    hπOpen.comp (e.symm.isOpenMap.comp hU.isOpenEmbedding_subtypeVal.isOpenMap)
  have hOpenE : IsOpenMap E := by
    intro S hS
    have hImage : E '' S = Subtype.val ⁻¹' ((fun q : U => L q.val) '' S) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, he⟩
        exact ⟨q, hq, Subtype.ext he⟩
    rw [hImage]
    exact (hOpenAmb S hS).preimage continuous_subtype_val
  refine ⟨U, hpU, E, hU,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hE hInj hOpenE,
    ?_, Subtype.ext hpx, ?_, ?_⟩
  · rintro _ ⟨q, _, rfl⟩
    exact ⟨q.property.1.2.1, by
      rw [← hPre]
      exact q.property.1.2.2⟩
  · intro q
    refine ⟨rfl, (finiteCut_cuff_distance_eq_radial Δ F hs hd z hz k q.val q.property.2.2).trans ?_⟩
    have hv := q.property.2.1
    rcases hσ with rfl | rfl
    · change 0 < 1 * q.val.1 at hv
      simp only [one_mul] at *
      exact abs_of_pos hv
    · change 0 < -1 * q.val.1 at hv
      simp only [neg_one_mul, neg_pos] at *
      exact abs_of_neg hv

  · let A := actualCutLiftFrame Δ (i k).val.1.val (i k).val.2
    let L := Real.toNNReal (1 + ell k * Real.cosh (width k))
    have hBand := actual_fermi_lipschitzOn_radial_band Γ A (ell k) (width k)
      (finiteCutBoundaryPeriod_pos Δ F hs hd z hz k).le ((abs_nonneg _).trans hp.le)
    have hFormula (q : U) : (E q).val = actualFermiMap Γ A (ell k) q.val :=
      congrArg π (actualCutLiftFermiChart_symm_frame Δ (i k).val.1.val (i k).val.2 q.val)
    refine ⟨L, LipschitzWith.of_dist_le_mul fun q q' => ?_⟩
    change dist (E q).val (E q').val ≤ (L : ℝ) * dist q.val q'.val
    rw [hFormula, hFormula]
    exact hBand.dist_le_mul q.val
      (show |q.val.1| ≤ width k from q.property.2.2.le) q'.val
      (show |q'.val.1| ≤ width k from q'.property.2.2.le)

/-- The local open chart uses a prescribed Fermi lift of the physical
point. Its image can be shrunk to any prescribed relative neighborhood. -/
theorem finiteCut_local_fermi_coordinates_at_lift (k : K) (p : ℝ × ℝ) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hpSign : 0 < σ * p.1) (hp : |p.1| < width k)
    {x : X} (hpx : OrbitSurface.projection Γ ((fermi k).symm p) = x.val)
    (hxInterior : x ∈ relativeInterior Γ Y) (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (U : Set (ℝ × ℝ)) (hpU : p ∈ U) (chart : U → X),
      IsOpen U ∧ IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart ⟨p, hpU⟩ = x ∧
      ∀ q : U,
        (chart q).val = OrbitSurface.projection Γ ((fermi k).symm q.val) ∧
        infDist (chart q).val (cuff k) = σ * q.val.1 := by
  obtain ⟨U, hpU, chart, hU, hChart, hRange, hPoint, hCoord, _⟩ :=
    finiteCut_local_fermi_coordinates_at_lift_lipschitz Δ F hs hd z hz k p σ hσ hpSign hp
      hpx hxInterior W hW hxW
  exact ⟨U, hpU, chart, hU, hChart, hRange, hPoint, hCoord⟩

/-- A point on an inward seam admits an open Fermi chart inside the actual
piece in which membership in the physical strip is a radial half-plane. -/
theorem finiteCut_metric_strip_local_fermi_coordinates (k : K)
    {r : ℝ} (hr : 0 < r) (hrw : r < width k) {x : X} (hxLevel : infDist x.val (cuff k) = r)
    (hxInterior : x ∈ relativeInterior Γ Y)
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (σ : ℝ) (p : ℝ × ℝ) (U : Set (ℝ × ℝ)) (hpU : p ∈ U) (chart : U → X),
      (σ = 1 ∨ σ = -1) ∧ IsOpen U ∧ IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart ⟨p, hpU⟩ = x ∧
      ∀ q : U,
        (chart q).val = OrbitSurface.projection Γ ((fermi k).symm q.val) ∧
        infDist (chart q).val (cuff k) = σ * q.val.1 := by
  let π := OrbitSurface.projection Γ
  let e := fermi k
  have hTube : x.val ∈ π '' (e.symm '' {q : ℝ × ℝ | |q.1| < width k}) := by
    change x.val ∈ OrbitSurface.projection Γ '' _
    rw [actual_child_lift_tube_image Δ F z (i k).val.1.val (i k).val.2 (width k)]
    change infDist x.val (cuff k) < width k
    rwa [hxLevel]
  obtain ⟨_, ⟨p, hp, rfl⟩, hpx⟩ := hTube
  have hpL : |p.1| = r := by
    have hEq := finiteCut_cuff_distance_eq_radial Δ F hs hd z hz k p hp
    apply hEq.symm.trans
    change infDist (π (e.symm p)) (cuff k) = r
    rwa [hpx]
  have hp0 : p.1 ≠ 0 := by
    intro h
    rw [h, abs_zero] at hpL
    exact hr.ne' hpL.symm
  obtain ⟨σ, hσ, hpSign⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * p.1 := by
    rcases lt_or_gt_of_ne hp0 with hNeg | hPos
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_mul, neg_pos] using hNeg⟩
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hPos⟩
  obtain ⟨U, hpU, chart, hU, hChart, hRange, hPoint, hDist⟩ :=
    finiteCut_local_fermi_coordinates_at_lift Δ F hs hd z hz k p σ hσ hpSign hp
      hpx hxInterior W hW hxW
  exact ⟨σ, p, U, hpU, chart, hσ, hU, hChart, hRange, hPoint, hDist⟩

/-- The local graph of a transverse old interface is read in a physical
open chart using its own prescribed Fermi lift. Both parameter directions
use that same chart, which can be placed inside any relative neighborhood. -/
theorem finiteCut_transverse_graph_in_physical_seam_chart_with_angle
    (P : (ℝ → ℝ) → Prop) (k : K)
    (p : ℝ → OrbitSurface Γ) (t : ℝ)
    (hRegular : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hGraph : LocalFermiCuffGraphWithAngle Δ F hs hd z hz P k p t)
    {x : X} (hpx : p t = x.val) (hxInterior : x ∈ relativeInterior Γ Y)
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    let d (s : ℝ) := infDist (p s) (cuff k)
    let r := d t
    ∃ (σ : ℝ) (g : ℝ → ℝ) (U : Set (ℝ × ℝ))
      (hCenter : (σ * r, g r) ∈ U) (chart : U → X) (inv : ℝ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ ContDiffAt ℝ (⊤ : ℕ∞) g r ∧
      IsOpen U ∧ IsOpenEmbedding chart ∧ range chart ⊆ relativeInterior Γ Y ∩ W ∧
      chart ⟨(σ * r, g r), hCenter⟩ = x ∧ ContinuousAt inv r ∧ inv r = t ∧
      (∀ q : U, infDist (chart q).val (cuff k) = σ * q.val.1) ∧
      (∀ᶠ s in 𝓝 t, ∃ q : U, q.val = (σ * d s, g (d s)) ∧ (chart q).val = p s) ∧
      (∀ᶠ u in 𝓝 r, ∃ q : U, q.val = (σ * u, g u) ∧ (chart q).val = p (inv u)) ∧
      (∀ q : U, (chart q).val = OrbitSurface.projection Γ ((fermi k).symm q.val)) ∧
      (∃ L : ℝ≥0, LipschitzWith L chart) ∧ P g := by
  let d (s : ℝ) := infDist (p s) (cuff k)
  let r := d t
  obtain ⟨σ, g, inv, hσ, hg, hTrace, hInv, hInvT, hInvTrace, hProp⟩ := hGraph
  have hTraceCenter := hTrace.eq_of_nhds
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hPos : 0 < σ * (σ * r) := by
    rw [← mul_assoc, hσsq, one_mul]
    exact hNear.1
  have hPosR : 0 < r := hNear.1
  have hWidth : |σ * r| < width k := by
    rcases hσ with rfl | rfl <;> simpa only [one_mul, neg_one_mul, abs_neg, abs_of_pos hPosR]
      using (show r < width k from hNear.2)
  have hChartCenter :
      OrbitSurface.projection Γ ((fermi k).symm (σ * r, g r)) = x.val :=
    hTraceCenter.symm.trans hpx
  obtain ⟨U, hCenter, chart, hU, hChart, hRange, hPoint, hCoord, hLip⟩ :=
    finiteCut_local_fermi_coordinates_at_lift_lipschitz Δ F hs hd z hz k (σ * r, g r) σ hσ hPos
      hWidth hChartCenter hxInterior W hW hxW
  have hp : ContinuousAt p t := by
    obtain ⟨v, hpv, hv, _⟩ := hRegular
    have hvC : ContinuousAt v t :=
      UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr hv.continuousAt
    exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp hvC).congr hpv.symm
  have hdC : ContinuousAt d t := (continuous_infDist_pt (s := cuff k)).continuousAt.comp hp
  have hQ : ContinuousAt (fun u : ℝ => (σ * u, g u)) r :=
    (continuous_const.mul continuous_id).continuousAt.prodMk hg.continuousAt
  have hNearU : ∀ᶠ u in 𝓝 r, (σ * u, g u) ∈ U := hQ (hU.mem_nhds hCenter)
  refine ⟨σ, g, U, hCenter, chart, inv, hσ, hg, hU, hChart, hRange, hPoint,
    hInv, hInvT, fun q => (hCoord q).2, ?_, ?_, fun q => (hCoord q).1, hLip, hProp⟩
  · filter_upwards [hdC.eventually hNearU, hTrace] with s hsU hs
    exact ⟨⟨(σ * d s, g (d s)), hsU⟩, rfl, (hCoord _).1.trans hs.symm⟩
  · filter_upwards [hNearU, hInvTrace] with u hu hpu
    exact ⟨⟨(σ * u, g u), hu⟩, rfl, (hCoord _).1.trans hpu.2.symm⟩

/-- The local graph of a transverse old interface is read in a physical
open chart using its own prescribed Fermi lift. Both parameter directions
use that same chart, which can be placed inside any relative neighborhood. -/
theorem finiteCut_transverse_graph_in_physical_seam_chart_lipschitz (k : K)
    (p : ℝ → OrbitSurface Γ) (t : ℝ)
    (hRegular : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hGraph : LocalFermiCuffGraph Δ F hs hd z hz k p t)
    {x : X} (hpx : p t = x.val) (hxInterior : x ∈ relativeInterior Γ Y)
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    let d (s : ℝ) := infDist (p s) (cuff k)
    let r := d t
    ∃ (σ : ℝ) (g : ℝ → ℝ) (U : Set (ℝ × ℝ))
      (hCenter : (σ * r, g r) ∈ U) (chart : U → X) (inv : ℝ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ ContDiffAt ℝ (⊤ : ℕ∞) g r ∧
      IsOpen U ∧ IsOpenEmbedding chart ∧ range chart ⊆ relativeInterior Γ Y ∩ W ∧
      chart ⟨(σ * r, g r), hCenter⟩ = x ∧ ContinuousAt inv r ∧ inv r = t ∧
      (∀ q : U, infDist (chart q).val (cuff k) = σ * q.val.1) ∧
      (∀ᶠ s in 𝓝 t, ∃ q : U, q.val = (σ * d s, g (d s)) ∧ (chart q).val = p s) ∧
      (∀ᶠ u in 𝓝 r, ∃ q : U, q.val = (σ * u, g u) ∧ (chart q).val = p (inv u)) ∧
      (∀ q : U, (chart q).val = OrbitSurface.projection Γ ((fermi k).symm q.val)) ∧
      ∃ L : ℝ≥0, LipschitzWith L chart := by
  obtain ⟨σ, g, U, hCenter, chart, inv, hσ, hg, hU, hChart, hRange, hPoint,
    hInv, hInvT, hDist, hFwd, hRev, hProjection, hLip, _⟩ :=
    finiteCut_transverse_graph_in_physical_seam_chart_with_angle Δ F hs hd z hz
      (fun _ => True) k p t hRegular hNear
      (hGraph.withUnconstrainedAngle Δ F hs hd z hz) hpx hxInterior W hW hxW
  exact ⟨σ, g, U, hCenter, chart, inv, hσ, hg, hU, hChart, hRange, hPoint,
    hInv, hInvT, hDist, hFwd, hRev, hProjection, hLip⟩

/-- The local graph of a transverse old interface is read in a physical
open chart using its own prescribed Fermi lift. Both parameter directions
use that same chart, which can be placed inside any relative neighborhood. -/
theorem finiteCut_transverse_graph_in_physical_seam_chart (k : K)
    (p : ℝ → OrbitSurface Γ) (t : ℝ)
    (hRegular : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hGraph : LocalFermiCuffGraph Δ F hs hd z hz k p t)
    {x : X} (hpx : p t = x.val) (hxInterior : x ∈ relativeInterior Γ Y)
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    let d (s : ℝ) := infDist (p s) (cuff k)
    let r := d t
    ∃ (σ : ℝ) (g : ℝ → ℝ) (U : Set (ℝ × ℝ))
      (hCenter : (σ * r, g r) ∈ U) (chart : U → X) (inv : ℝ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ ContDiffAt ℝ (⊤ : ℕ∞) g r ∧
      IsOpen U ∧ IsOpenEmbedding chart ∧ range chart ⊆ relativeInterior Γ Y ∩ W ∧
      chart ⟨(σ * r, g r), hCenter⟩ = x ∧ ContinuousAt inv r ∧ inv r = t ∧
      (∀ q : U, infDist (chart q).val (cuff k) = σ * q.val.1) ∧
      (∀ᶠ s in 𝓝 t, ∃ q : U, q.val = (σ * d s, g (d s)) ∧ (chart q).val = p s) ∧
      (∀ᶠ u in 𝓝 r, ∃ q : U, q.val = (σ * u, g u) ∧ (chart q).val = p (inv u)) := by
  obtain ⟨σ, g, U, hCenter, chart, inv, hσ, hg, hU, hChart, hRange, hPoint, hInv, hInvT,
      hDist, hFwd, hRev, _, _⟩ :=
    finiteCut_transverse_graph_in_physical_seam_chart_lipschitz Δ F hs hd z hz k p t hRegular hNear
      hGraph hpx hxInterior W hW hxW
  exact ⟨σ, g, U, hCenter, chart, inv, hσ, hg, hU, hChart, hRange, hPoint, hInv, hInvT, hDist,
    hFwd, hRev⟩

end WP.Spectral.RelativeGeodesic
