import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStripCornerContacts
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PeriodicFibers
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAlignedCornerChart
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPhysicalSeamChart
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRoundedLevelChart
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStripContactGerms

/-! Reading a transverse old trace in the physical metric seam chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace WP.Spectral.RelativeGeodesic

open Set Filter Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal
open MeasureTheory
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.RootedGeodesics

/-- For a simple periodic trace, its full image agrees near a chosen point
with the image from any neighborhood of the specified real parameter. -/
theorem periodic_trace_locally_parameter_neighborhood
    {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ → X}
    (hf : Continuous f) (hp : Function.Periodic f 1) (hi : InjOn f (Ico 0 1))
    {t : ℝ} {A : Set ℝ} (hA : A ∈ 𝓝 t) :
    ∀ᶠ y in 𝓝 (f t), y ∈ range f ↔ y ∈ f '' A := by
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp hA
  let e := min δ (1 / 4)
  have he : 0 < e := lt_min hδ (by norm_num)
  have heδ : e ≤ δ := min_le_left _ _
  have hSmall : Ioo (t - e) (t + e) ⊆ A := by
    intro s hs
    apply hδA
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let K := f '' Icc (t + e) (t + 1 - e)
  have hK : IsClosed K := (isCompact_Icc.image hf).isClosed
  have hAway : f t ∉ K := by
    rintro ⟨s, hs, hst⟩
    obtain ⟨n, hn⟩ := (periodic_eq_iff one_pos hp hi t s).mp hst.symm
    rw [mul_one] at hn
    have hPos : (0 : ℝ) < n := by linarith [hs.1]
    have hLt : (n : ℝ) < 1 := by linarith [hs.2]
    have hZPos : (0 : ℤ) < n := by exact_mod_cast hPos
    have hZLt : n < (1 : ℤ) := by exact_mod_cast hLt
    omega
  have hOut : ∀ᶠ y in 𝓝 (f t), y ∉ K := hK.isOpen_compl.mem_nhds hAway
  filter_upwards [hOut] with y hy
  constructor
  · rintro ⟨s, hs⟩
    let u := toIcoMod one_pos t s
    have hu : u ∈ Ico t (t + 1) := toIcoMod_mem_Ico one_pos t s
    have hus : f u = f s := hp.sub_zsmul_eq (toIcoDiv one_pos t s)
    by_cases hU : u < t + e
    · exact ⟨u, hSmall ⟨by linarith [hu.1], hU⟩, hus.trans hs⟩
    · have hNear : t + 1 - e < u := by
        by_contra h
        exact hy ⟨u, ⟨le_of_not_gt hU, le_of_not_gt h⟩, hus.trans hs⟩
      have hShift : f (u - 1) = f u := by
        simpa only [sub_add_cancel] using (hp (u - 1)).symm
      exact ⟨u - 1, hSmall ⟨by linarith, by linarith [hu.2]⟩,
        hShift.trans (hus.trans hs)⟩
  · rintro ⟨s, _, rfl⟩
    exact mem_range_self s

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
local notation "liftIdx" k:max => boundaryComponentLift Δ F hs hd z hz k
local notation "fermi" k:max => actualCutLiftFermiChart Δ (liftIdx k).val.1.val (liftIdx k).val.2
local notation "ell" k:max => finiteCutBoundaryPeriod Δ F hs hd z hz k
local notation "width" k:max => Real.arsinh (1 / Real.sinh (ell k / 2))
local notation "cuff" k:max => closingCuff Δ F hs hd z hz k

/-- A smooth corner chart on the intrinsic piece has an open lift into
the actual upper half plane and a smooth inverse near every lifted point. -/
def SmoothPhysicalCornerChart (chart : ℝ × ℝ → X) : Prop :=
  ∃ up : ℝ × ℝ → ℍ, IsOpenEmbedding up ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun q => (up q : ℂ)) ∧
    (∀ q, (chart q).val = OrbitSurface.projection Γ (up q)) ∧
    ∃ inv : ℂ → ℝ × ℝ, ∀ q, inv (up q : ℂ) = q ∧
      ContDiffAt ℝ (⊤ : ℕ∞) inv (up q : ℂ)

/-- When the old frontier is read from the local parametrization of its
one embedded component, a transverse physical seam contact has a genuine
corner chart for the original simultaneous strip assignment. -/
theorem finiteCut_actual_corner_chart_of_local_trace_with_angle {δ ε : ℝ}
    (P : (ℝ → ℝ) → Prop) {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (k : K) (hk : k ∈ Q.fill ∨ k ∈ Q.empty)
    {x : X} (hxStrip : x ∈ frontier (Q.strip k))
    (p : ℝ → OrbitSurface Γ) (t : ℝ) (hpx : p t = x.val)
    (hRegular : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hMetric : Q.strip k = {y : X | infDist y.val (cuff k) < infDist (p t) (cuff k)})
    (hGraph : LocalFermiCuffGraphWithAngle Δ F hs hd z hz P k p t)
    (hOld : ∀ B : Set ℝ, B ∈ 𝓝 t → ∃ A : Set ℝ, A ∈ 𝓝 t ∧ A ⊆ B ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier E ↔ ∃ s ∈ A, p s = y.val)
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (above : Bool) (chart : ℝ × ℝ → X) (L : ℝ≥0), IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart (0, 0) = x ∧
      chart ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty = cornerSide above abs ∧
      LipschitzOnWith L chart (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
      ∃ (σ ρ τ : ℝ) (g : ℝ → ℝ), σ * σ = 1 ∧ 0 < ρ ∧ τ * τ = 1 ∧ P g ∧
        let A := actualCutLiftFrame Δ (liftIdx k).val.1.val (liftIdx k).val.2
        let up := actualAlignedCornerLift A (ell k) (infDist (p t) (cuff k)) σ ρ τ g
        IsOpenEmbedding up ∧ ∀ q, (chart q).val = OrbitSurface.projection Γ (up q) := by
  let d (s : ℝ) := infDist (p s) (cuff k)
  let r := d t
  obtain ⟨W₀, hW₀, hxW₀, hFill, hEmpty⟩ :=
    assignedRelativeSide_locally_at_active_strip (D := E) Q.separate Q.disjoint_strips hxStrip.1
  obtain ⟨σ, g, U, hCenter, φ, inv, hσ, hg, hU, hφ, hRange, hPoint, hInv, hInvT,
      hDist, hForward, hReverse, hφProjection, ⟨Lφ, hφLip⟩, hAngleCert⟩ :=
    finiteCut_transverse_graph_in_physical_seam_chart_with_angle Δ F hs hd z hz P k p t hRegular hNear
      hGraph hpx (Q.internal_seam k hk hxStrip) (W₀ ∩ W) (hW₀.inter hW) ⟨hxW₀, hxW⟩
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let c : U := ⟨(σ * r, g r), hCenter⟩
  let B := {s : ℝ | ∃ q : U, q.val = (σ * d s, g (d s)) ∧ (φ q).val = p s}
  obtain ⟨A, hA, hAB, hTrace⟩ := hOld B hForward
  have hOldChart : ∀ᶠ q in 𝓝 c, φ q ∈ frontier E ↔ ∃ s ∈ A, p s = (φ q).val := by
    have hPre : {y : X | y ∈ frontier E ↔ ∃ s ∈ A, p s = y.val} ∈ 𝓝 (φ c) := by
      rw [show φ c = x from hPoint]
      exact hTrace
    exact (hφ.continuous.continuousAt : ContinuousAt φ c) hPre
  have hInvA : ∀ᶠ u in 𝓝 r, inv u ∈ A :=
    hInv (by simpa only [hInvT] using hA)
  let v (q : U) := σ * q.val.1
  have hvC : Continuous v :=
    continuous_const.mul (continuous_fst.comp continuous_subtype_val)
  have hv0 : v c = r := by
    change σ * (σ * r) = r
    rw [← mul_assoc, hσsq, one_mul]
  have hGraphInChart : ∀ᶠ q in 𝓝 c, φ q ∈ frontier E ↔ q.val.2 = g (v q) := by
    have hLocalInverse : ∀ᶠ q in 𝓝 c, inv (v q) ∈ A ∧
        ∃ q' : U, q'.val = (σ * v q, g (v q)) ∧ (φ q').val = p (inv (v q)) := by
      have hPre : {u : ℝ | inv u ∈ A ∧
          ∃ q' : U, q'.val = (σ * u, g u) ∧ (φ q').val = p (inv u)} ∈ 𝓝 (v c) := by
        rw [hv0]
        exact hInvA.and hReverse
      exact (hvC.continuousAt : ContinuousAt v c) hPre
    filter_upwards [hOldChart, hLocalInverse] with q hOld' hInv'
    constructor
    · intro hq
      obtain ⟨s, hsA, hps⟩ := hOld'.mp hq
      obtain ⟨q', hq', hφq'⟩ := hAB hsA
      have he : q' = q := hφ.injective (Subtype.ext (hφq'.trans hps))
      have hds : d s = v q := by
        change infDist (p s) (cuff k) = σ * q.val.1
        rw [hps, hDist q]
      have hAngle : q'.val.2 = g (d s) := congrArg Prod.snd hq'
      rw [he] at hAngle
      exact hAngle.trans (congrArg g hds)
    · intro hq
      obtain ⟨hA', q', hq', hq'p⟩ := hInv'
      have hFirst : σ * v q = q.val.1 := by change σ * (σ * q.val.1) = _; rw [← mul_assoc, hσsq, one_mul]
      have he : q' = q := Subtype.ext (hq'.trans (Prod.ext hFirst hq.symm))
      exact hOld'.mpr ⟨inv (v q), hA', hq'p.symm.trans (congrArg (fun u => (φ u).val) he)⟩
  obtain ⟨N, hNSub, hN, hcN⟩ := _root_.mem_nhds_iff.mp hGraphInChart
  obtain ⟨N', hN', hNN⟩ := isOpen_induced_iff (f := (Subtype.val : U → ℝ × ℝ)) |>.mp hN
  let U' := U ∩ N'
  have hU' : IsOpen U' := hU.inter hN'
  have hCenter' : (σ * r, g r) ∈ U' :=
    ⟨hCenter, show c ∈ Subtype.val ⁻¹' N' from by rwa [hNN]⟩
  let j (q : U') : U := ⟨q.val, q.property.1⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j hU.isOpenEmbedding_subtypeVal hU'.isOpenEmbedding_subtypeVal
  let ψ := φ ∘ j
  have hψ := hφ.comp hj
  have hjIso : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  have hψLip : LipschitzWith Lφ ψ := by
    simpa only [mul_one] using hφLip.comp hjIso.lipschitzWith
  have hOldψ (q : U') : ψ q ∈ frontier E ↔ q.val.2 = g (σ * q.val.1) := by
    have hjN : j q ∈ N := by rw [← hNN]; exact q.property.2
    exact hNSub hjN
  have hStripψ (q : U') : ψ q ∈ Q.strip k ↔ σ * q.val.1 < r := by
    rw [hMetric]
    change infDist (φ (j q)).val (cuff k) < r ↔ _
    rw [hDist]
  have hFinish (fill : Bool) (hLocal :
      assignedRelativeSide E Q.strip Q.fill Q.empty ∩ W₀ =
        (if fill then E ∪ Q.strip k else E \ closure (Q.strip k)) ∩ W₀) :
      ∃ (above : Bool) (chart : ℝ × ℝ → X) (L : ℝ≥0), IsOpenEmbedding chart ∧
        range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart (0, 0) = x ∧
        chart ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty = cornerSide above abs ∧
      LipschitzOnWith L chart (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
      ∃ (σ ρ τ : ℝ) (g : ℝ → ℝ), σ * σ = 1 ∧ 0 < ρ ∧ τ * τ = 1 ∧ P g ∧
        let A := actualCutLiftFrame Δ (liftIdx k).val.1.val (liftIdx k).val.2
        let up := actualAlignedCornerLift A (ell k) (infDist (p t) (cuff k)) σ ρ τ g
        IsOpenEmbedding up ∧ ∀ q, (chart q).val = OrbitSurface.projection Γ (up q) := by
    obtain ⟨e, L, he, heRange, hCenterE, heShape, heLip, ρ, τ, param, hρ, hτ,
      hParamEq, hParamEmb, hParamFormula⟩ :=
      exists_corner_chart_of_signed_radial_graph_lipschitz_with_coordinates
        hE.1 hE.2.1 hU' hσsq hg hCenter' ψ hψ hψLip hOldψ hStripψ fill
    have hEAll : range e ⊆ relativeInterior Γ Y ∩ (W₀ ∩ W) := by
      intro y hy
      obtain ⟨q, rfl⟩ := heRange hy
      exact hRange (mem_range_self (j q))
    have hEq : e ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty =
        e ⁻¹' (if fill then E ∪ Q.strip k else E \ closure (Q.strip k)) := by
      ext q
      have hqW := (hEAll (mem_range_self q)).2.1
      have heq : e q ∈ assignedRelativeSide E Q.strip Q.fill Q.empty ∩ W₀ ↔
          e q ∈ (if fill then E ∪ Q.strip k else E \ closure (Q.strip k)) ∩ W₀ := by rw [hLocal]
      simpa only [Set.mem_preimage, mem_inter_iff, hqW, and_true] using heq
    let A := actualCutLiftFrame Δ (liftIdx k).val.1.val (liftIdx k).val.2
    let up := actualAlignedCornerLift A (ell k) r σ ρ τ g
    have hLift (q : ℝ × ℝ) : (fermi k).symm (param q).val = up q := by
      rw [actualCutLiftFermiChart_symm_frame, hParamFormula]
      rfl
    have hUpEmb : IsOpenEmbedding up := by
      rw [← funext hLift]
      exact (fermi k).symm.isOpenEmbedding.comp (hU'.isOpenEmbedding_subtypeVal.comp hParamEmb)
    have hProj (q : ℝ × ℝ) : (e q).val = OrbitSurface.projection Γ (up q) := by
      rw [hParamEq]
      change (φ (j (param q))).val = _
      rw [hφProjection]
      exact congrArg (OrbitSurface.projection Γ) (hLift q)
    have hτsq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    exact ⟨!fill, e, L, he, fun _ hx => ⟨(hEAll hx).1, (hEAll hx).2.2⟩,
      hCenterE.trans hPoint, hEq.trans heShape, heLip, σ, ρ, τ, g,
      hσsq, hρ, hτsq, hAngleCert, hUpEmb, hProj⟩
  rcases hk with hk | hk
  · exact hFinish true (hFill hk)
  · exact hFinish false (hEmpty hk)

/-- When the old frontier is read from the local parametrization of its
one embedded component, a transverse physical seam contact has a genuine
corner chart for the original simultaneous strip assignment. -/
theorem finiteCut_actual_corner_chart_of_local_trace_lipschitz {δ ε : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (k : K) (hk : k ∈ Q.fill ∨ k ∈ Q.empty)
    {x : X} (hxStrip : x ∈ frontier (Q.strip k))
    (p : ℝ → OrbitSurface Γ) (t : ℝ) (hpx : p t = x.val)
    (hRegular : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hMetric : Q.strip k = {y : X | infDist y.val (cuff k) < infDist (p t) (cuff k)})
    (hGraph : LocalFermiCuffGraph Δ F hs hd z hz k p t)
    (hOld : ∀ B : Set ℝ, B ∈ 𝓝 t → ∃ A : Set ℝ, A ∈ 𝓝 t ∧ A ⊆ B ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier E ↔ ∃ s ∈ A, p s = y.val)
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (above : Bool) (chart : ℝ × ℝ → X) (L : ℝ≥0), IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart (0, 0) = x ∧
      chart ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty = cornerSide above abs ∧
      LipschitzOnWith L chart (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  obtain ⟨above, chart, L, hc, hRange, hOrigin, hSide, hLip, _⟩ :=
    finiteCut_actual_corner_chart_of_local_trace_with_angle Δ F hs hd z hz (fun _ => True) Q hE k hk
      hxStrip p t hpx hRegular hNear hMetric (hGraph.withUnconstrainedAngle Δ F hs hd z hz)
      hOld W hW hxW
  exact ⟨above, chart, L, hc, hRange, hOrigin, hSide, hLip⟩

/-- When the old frontier is read from the local parametrization of its
one embedded component, a transverse physical seam contact has a genuine
corner chart for the original simultaneous strip assignment. -/
theorem finiteCut_actual_corner_chart_of_local_trace_smooth {δ ε : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (k : K) (hk : k ∈ Q.fill ∨ k ∈ Q.empty)
    {x : X} (hxStrip : x ∈ frontier (Q.strip k))
    (p : ℝ → OrbitSurface Γ) (t : ℝ) (hpx : p t = x.val)
    (hRegular : ∀ᶠ s in 𝓝 t, regularOrbitCurveAt Γ p s)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hMetric : Q.strip k = {y : X | infDist y.val (cuff k) < infDist (p t) (cuff k)})
    (hGraph : LocalFermiCuffGraph Δ F hs hd z hz k p t)
    (hOld : ∀ B : Set ℝ, B ∈ 𝓝 t → ∃ A : Set ℝ, A ∈ 𝓝 t ∧ A ⊆ B ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier E ↔ ∃ s ∈ A, p s = y.val)
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (above : Bool) (chart : ℝ × ℝ → X) (L : ℝ≥0), IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart (0, 0) = x ∧
      chart ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty = cornerSide above abs ∧
      LipschitzOnWith L chart (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧ SmoothPhysicalCornerChart Δ F z chart := by
  have hh := finiteCut_fermi_graph_with_smooth_angle Δ F hs hd z hz k p t hRegular hNear hGraph
  obtain ⟨above, e, L, he, hRange, hOrigin, hSide, hLip, σ, ρ, τ, g, hσ, hρ, hτ, hg, hUp, hProj⟩ :=
    finiteCut_actual_corner_chart_of_local_trace_with_angle
      Δ F hs hd z hz (ContDiff ℝ (⊤ : ℕ∞)) Q hE k hk hxStrip p t hpx hRegular.self_of_nhds
      hNear hMetric hh hOld W hW hxW
  let A := actualCutLiftFrame Δ (liftIdx k).val.1.val (liftIdx k).val.2
  let r := infDist (p t) (cuff k)
  have hCert := actual_aligned_corner_lift_smooth_inverse A (ell k) r σ ρ τ
    (finiteCutBoundaryPeriod_pos Δ F hs hd z hz k).ne' hσ hρ hτ hg
  exact ⟨above, e, L, he, hRange, hOrigin, hSide, hLip, actualAlignedCornerLift A (ell k) r σ ρ τ g,
    hUp, hCert.1, hProj, hCert.2⟩

/-- Every actual old-interface contact with a regular chosen physical strip
has the required local corner chart, for closed-loop contacts including the
period seam and for proper-arc contacts inside the original piece. -/
theorem finiteCut_regularClosingStrips_contact_corner_chart_smooth {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    (k : K) (hk : k ∈ Q.fill ∨ k ∈ Q.empty)
    {x : X} (hxOld : x ∈ frontier E) (hxStrip : x ∈ frontier (Q.strip k))
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (above : Bool) (chart : ℝ × ℝ → X) (L : ℝ≥0), IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart (0, 0) = x ∧
      chart ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty = cornerSide above abs ∧
      LipschitzOnWith L chart (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧ SmoothPhysicalCornerChart Δ F z chart := by
  obtain ⟨n, m, f, a, hf, ha, hff, haa, hfa, hFront, hStrips⟩ := hQ.2
  obtain ⟨r, hr, hrw, _, hStrip, _, hLoops, hArcs⟩ := hStrips k hk
  let d (y : X) := infDist y.val (cuff k)
  have hdC : Continuous d := (continuous_infDist_pt (s := cuff k)).comp continuous_subtype_val
  have hxR : d x = r := by
    have hCl : closure (Q.strip k) ⊆ {y | d y ≤ r} := by
      rw [hStrip]
      exact closure_minimal (fun y (hy : d y < r) => show d y ≤ r from hy.le)
        (isClosed_le hdC continuous_const)
    have hNo : ¬ d x < r := by
      intro h
      apply hxStrip.2
      rw [(Q.open_strip k).interior_eq, hStrip]
      exact h
    exact le_antisymm (hCl hxStrip.1) (not_lt.mp hNo)
  let Trace : Fin n ⊕ Fin m → Set X := Sum.elim (fun j => (f j).trace) (fun j => range (a j))
  have hTrace : frontier E = ⋃ j, Trace j := by
    rw [hFront]
    ext y
    constructor
    · rintro (h | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inl j, hj⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inr j, hj⟩
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      rcases j with j | j
      · exact Or.inl (mem_iUnion.mpr ⟨j, hj⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
  have hTraceC (j : Fin n ⊕ Fin m) : IsCompact (Trace j) := by
    rcases j with j | j
    · exact isCompact_range (f j).map.continuous
    · exact isCompact_range (a j).continuous
  have hTraceDisj : Pairwise (fun i j => Disjoint (Trace i) (Trace j)) := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j
    · exact hff (fun h => hij (congrArg Sum.inl h))
    · exact hfa i j
    · exact (hfa j i).symm
    · exact haa (fun h => hij (congrArg Sum.inr h))
  obtain ⟨j, hxJ⟩ := mem_iUnion.mp (hTrace ▸ hxOld)
  have hNearTrace := finite_compact_traces_locally_one hTraceC hTraceDisj hxJ
  rw [← hTrace] at hNearTrace
  rcases j with j | j
  · change x ∈ range (f j).map at hxJ
    obtain ⟨t, rfl⟩ := hxJ
    obtain ⟨p, hPeriod, hp, hReg, hGraph⟩ := hLoops j
    have hpRad : infDist (p t.val) (cuff k) = r := by rw [hp]; exact hxR
    have hpNear : infDist (p t.val) (cuff k) ∈ Ioo 0 (width k) := by rw [hpRad]; exact ⟨hr, hrw⟩
    have hpC : Continuous p := by
      apply continuous_iff_continuousAt.mpr
      intro s
      obtain ⟨v, hpv, hv, _⟩ := hReg s
      have hvC : ContinuousAt v s :=
        UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr hv.continuousAt
      exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp hvC).congr hpv.symm
    have hpInj : InjOn p (Ico (0 : ℝ) 1) := by
      intro s hs u hu he
      let s' : unitInterval := ⟨s, hs.1, hs.2.le⟩
      let u' : unitInterval := ⟨u, hu.1, hu.2.le⟩
      have hEq : (f j).map s' = (f j).map u' :=
        Subtype.ext ((hp s').symm.trans (he.trans (hp u')))
      exact congrArg Subtype.val ((hf j).1 (show s' ∈ Ico 0 1 from hs)
        (show u' ∈ Ico 0 1 from hu) hEq)
    have hpRange : range p = Subtype.val '' (f j).trace := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        let u := toIcoMod one_pos 0 s
        have hu : u ∈ Ico (0 : ℝ) 1 := toIcoMod_mem_Ico' one_pos s
        let u' : unitInterval := ⟨u, hu.1, hu.2.le⟩
        exact ⟨(f j).map u', mem_range_self u',
          (hp u').symm.trans (hPeriod.sub_zsmul_eq (toIcoDiv one_pos 0 s))⟩
      · rintro ⟨y, ⟨s, rfl⟩, rfl⟩
        exact ⟨s.val, hp s⟩
    have hImage (y : X) : y.val ∈ range p ↔ y ∈ (f j).trace := by
      rw [hpRange]
      constructor
      · rintro ⟨q, hq, hqy⟩
        exact Subtype.ext hqy ▸ hq
      · exact fun hy => mem_image_of_mem _ hy
    apply finiteCut_actual_corner_chart_of_local_trace_smooth Δ F hs hd z hz Q hE k hk hxStrip
      p t.val (hp t) (Eventually.of_forall hReg) hpNear (by rw [hpRad]; exact hStrip)
      (hGraph t hxR) _ W hW hxW
    intro B hB
    refine ⟨B, hB, subset_rfl, ?_⟩
    have hLocalP := periodic_trace_locally_parameter_neighborhood hpC hPeriod hpInj hB
    have hLocalP' : ∀ᶠ y in 𝓝 ((f j).map t), y.val ∈ range p ↔ y.val ∈ p '' B := by
      have hPre : {y : OrbitSurface Γ | y ∈ range p ↔ y ∈ p '' B} ∈ 𝓝 ((f j).map t).val := by
        rw [← hp t]
        exact hLocalP
      exact (continuous_subtype_val.continuousAt :
        ContinuousAt (Subtype.val : X → OrbitSurface Γ) ((f j).map t)) hPre
    filter_upwards [hNearTrace, hLocalP'] with y hy hPy
    exact hy.trans ((hImage y).symm.trans hPy)
  · change x ∈ range (a j) at hxJ
    obtain ⟨t, rfl⟩ := hxJ
    obtain ⟨p, hp, hReg, hGraph⟩ := hArcs j
    have hpRad : infDist (p t.val) (cuff k) = r := by rw [hp]; exact hxR
    have hpNear : infDist (p t.val) (cuff k) ∈ Ioo 0 (width k) := by rw [hpRad]; exact ⟨hr, hrw⟩
    have ht : (t : ℝ) ∈ Ioo 0 1 := by
      have hInt := Q.internal_seam k hk hxStrip
      constructor
      · apply lt_of_le_of_ne t.property.1
        intro e
        exact (ha j).2.1 (show a j 0 ∈ relativeInterior Γ Y from
          (show t = 0 from Subtype.ext e.symm) ▸ hInt)
      · apply lt_of_le_of_ne t.property.2
        intro e
        exact (ha j).2.2.1 (show a j 1 ∈ relativeInterior Γ Y from
          (show t = 1 from Subtype.ext e) ▸ hInt)
    have hRegNear : ∀ᶠ u in 𝓝 t.val, regularOrbitCurveAt Γ p u :=
      (show ∀ᶠ u in 𝓝 t.val, u ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds ht).mono
        fun u hu => hReg u ⟨hu.1.le, hu.2.le⟩
    apply finiteCut_actual_corner_chart_of_local_trace_smooth Δ F hs hd z hz Q hE k hk hxStrip
      p t.val (hp t) hRegNear hpNear (by rw [hpRad]; exact hStrip)
      (hGraph t hxR) _ W hW hxW
    intro B hB
    have hN := inter_mem hB (isOpen_Ioo.mem_nhds ht)
    obtain ⟨A, hA, hAo, hAt⟩ := _root_.mem_nhds_iff.mp hN
    refine ⟨A, hAo.mem_nhds hAt, hA.trans inter_subset_left, ?_⟩
    have hLoc := compact_trace_locally_parameter_neighborhood (a j).continuous (ha j).1
      (hAo.preimage (continuous_subtype_val : Continuous (Subtype.val : unitInterval → ℝ))) hAt
    filter_upwards [hNearTrace, hLoc] with y hy hAy
    rw [hy]
    change y ∈ range (a j) ↔ ∃ s ∈ A, p s = y.val
    rw [hAy]
    constructor
    · rintro ⟨s, hsA, rfl⟩
      exact ⟨s.val, hsA, hp s⟩
    · rintro ⟨s, hsA, hsy⟩
      have hs := (hA hsA).2
      let s' : unitInterval := ⟨s, hs.1.le, hs.2.le⟩
      exact ⟨s', hsA, Subtype.ext ((hp s').symm.trans hsy)⟩

/-- Every actual old-interface contact with a regular chosen physical strip
has the required local corner chart, for closed-loop contacts including the
period seam and for proper-arc contacts inside the original piece. -/
theorem finiteCut_regularClosingStrips_contact_corner_chart_lipschitz {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    (k : K) (hk : k ∈ Q.fill ∨ k ∈ Q.empty)
    {x : X} (hxOld : x ∈ frontier E) (hxStrip : x ∈ frontier (Q.strip k))
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (above : Bool) (chart : ℝ × ℝ → X) (L : ℝ≥0), IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart (0, 0) = x ∧
      chart ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty = cornerSide above abs ∧
      LipschitzOnWith L chart (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  obtain ⟨above, chart, L, hc, hRange, hOrigin, hSide, hLip, _⟩ :=
    finiteCut_regularClosingStrips_contact_corner_chart_smooth Δ F hs hd z hz Q hE hQ
      k hk hxOld hxStrip W hW hxW
  exact ⟨above, chart, L, hc, hRange, hOrigin, hSide, hLip⟩

/-- All physical contacts of the regular closing strips admit a finite
family of disjoint interior corner charts. The charts read the regularized
assigned side directly, which is the side to which local rounding applies. -/
theorem finiteCut_regularClosingStrips_disjoint_corner_charts_smooth {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (hQ : RegularClosingStrips Δ F hs hd z hz Q R) :
    let S := frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
      ⋃ k ∈ Q.empty, frontier (Q.strip k))
    ∃ (n : ℕ) (contact : Fin n ≃ S) (above : Fin n → Bool)
      (chart : Fin n → ℝ × ℝ → X) (L : Fin n → ℝ≥0),
      (∀ i, IsOpenEmbedding (chart i) ∧ range (chart i) ⊆ relativeInterior Γ Y ∧
        chart i (0, 0) = (contact i).val ∧
        chart i ⁻¹' interior (closure (assignedRelativeSide E Q.strip Q.fill Q.empty)) =
          cornerSide (above i) abs ∧
        LipschitzOnWith (L i) (chart i) (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
        SmoothPhysicalCornerChart Δ F z (chart i)) ∧
      Pairwise (fun i j => Disjoint (range (chart i)) (range (chart j))) := by
  classical
  let S := frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
    ⋃ k ∈ Q.empty, frontier (Q.strip k))
  have hFinite : S.Finite := finiteCut_strip_corner_contacts_finite Δ F hs hd z hz Q hQ
  let : Fintype S := hFinite.fintype
  let n := Fintype.card S
  let contact : Fin n ≃ S := (Fintype.equivFin S).symm
  obtain ⟨W, hW, hDisjoint⟩ := finiteCut_strip_corner_contact_neighborhoods Δ F hs hd z hz Q hQ
  have hChart (i : Fin n) : ∃ (above : Bool) (chart : ℝ × ℝ → X) (L : ℝ≥0),
      IsOpenEmbedding chart ∧ range chart ⊆ relativeInterior Γ Y ∩ W (contact i).val ∧
      chart (0, 0) = (contact i).val ∧
      chart ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty = cornerSide above abs ∧
      LipschitzOnWith L chart (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧ SmoothPhysicalCornerChart Δ F z chart := by
    let x := (contact i).val
    have hx : x ∈ S := (contact i).property
    have hK : ∃ k, (k ∈ Q.fill ∨ k ∈ Q.empty) ∧ x ∈ frontier (Q.strip k) := by
      rcases hx.2 with hx | hx
      · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
        exact ⟨k, Or.inl hk, hx⟩
      · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
        exact ⟨k, Or.inr hk, hx⟩
    obtain ⟨k, hk, hxk⟩ := hK
    exact finiteCut_regularClosingStrips_contact_corner_chart_smooth Δ F hs hd z hz Q hE hQ
      k hk hx.1 hxk (W x) (hW x hx).1 (hW x hx).2.1
  choose above chart L hemb hRange horigin hside hLip hSmooth using hChart
  refine ⟨n, contact, above, chart, L, ?_, ?_⟩
  · intro i
    exact ⟨hemb i, (hRange i).trans inter_subset_left,
      horigin i, cornerSide_preimage_regularize continuous_abs (hemb i) (hside i),
      hLip i, hSmooth i⟩
  · intro i j hij
    have hne : (contact i).val ≠ (contact j).val :=
      fun he => hij (contact.injective (Subtype.ext he))
    exact (hDisjoint (contact i).property (contact j).property hne).mono
      ((hRange i).trans inter_subset_right) ((hRange j).trans inter_subset_right)

/-- All physical contacts of the regular closing strips admit a finite
family of disjoint interior corner charts. The charts read the regularized
assigned side directly, which is the side to which local rounding applies. -/
theorem finiteCut_regularClosingStrips_disjoint_corner_charts_lipschitz {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (hQ : RegularClosingStrips Δ F hs hd z hz Q R) :
    let S := frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
      ⋃ k ∈ Q.empty, frontier (Q.strip k))
    ∃ (n : ℕ) (contact : Fin n ≃ S) (above : Fin n → Bool)
      (chart : Fin n → ℝ × ℝ → X) (L : Fin n → ℝ≥0),
      (∀ i, IsOpenEmbedding (chart i) ∧ range (chart i) ⊆ relativeInterior Γ Y ∧
        chart i (0, 0) = (contact i).val ∧
        chart i ⁻¹' interior (closure (assignedRelativeSide E Q.strip Q.fill Q.empty)) =
          cornerSide (above i) abs ∧
        LipschitzOnWith (L i) (chart i) (Icc (-1) 1 ×ˢ Icc (-1) 1)) ∧
      Pairwise (fun i j => Disjoint (range (chart i)) (range (chart j))) := by
  obtain ⟨n, contact, above, chart, L, hCharts, hDisjoint⟩ :=
    finiteCut_regularClosingStrips_disjoint_corner_charts_smooth Δ F hs hd z hz Q hE hQ
  refine ⟨n, contact, above, chart, L, ?_, hDisjoint⟩
  intro j
  obtain ⟨hOpen, hInside, hOrigin, hCorner, hLip, _⟩ := hCharts j
  exact ⟨hOpen, hInside, hOrigin, hCorner, hLip⟩

/-- When the old frontier is read from the local parametrization of its
one embedded component, a transverse physical seam contact has a genuine
corner chart for the original simultaneous strip assignment. -/
theorem finiteCut_actual_corner_chart_of_local_trace {δ ε : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (k : K) (hk : k ∈ Q.fill ∨ k ∈ Q.empty)
    {x : X} (hxStrip : x ∈ frontier (Q.strip k))
    (p : ℝ → OrbitSurface Γ) (t : ℝ) (hpx : p t = x.val)
    (hRegular : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hMetric : Q.strip k = {y : X | infDist y.val (cuff k) < infDist (p t) (cuff k)})
    (hGraph : LocalFermiCuffGraph Δ F hs hd z hz k p t)
    (hOld : ∀ B : Set ℝ, B ∈ 𝓝 t → ∃ A : Set ℝ, A ∈ 𝓝 t ∧ A ⊆ B ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier E ↔ ∃ s ∈ A, p s = y.val)
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (above : Bool) (chart : ℝ × ℝ → X), IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart (0, 0) = x ∧
      chart ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty = cornerSide above abs := by
  obtain ⟨above, chart, _, hc, hRange, hOrigin, hSide, _⟩ :=
    finiteCut_actual_corner_chart_of_local_trace_lipschitz Δ F hs hd z hz Q hE k hk hxStrip
      p t hpx hRegular hNear hMetric hGraph hOld W hW hxW
  exact ⟨above, chart, hc, hRange, hOrigin, hSide⟩

/-- Every actual old-interface contact with a regular chosen physical strip
has the required local corner chart, for closed-loop contacts including the
period seam and for proper-arc contacts inside the original piece. -/
theorem finiteCut_regularClosingStrips_contact_corner_chart {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    (k : K) (hk : k ∈ Q.fill ∨ k ∈ Q.empty)
    {x : X} (hxOld : x ∈ frontier E) (hxStrip : x ∈ frontier (Q.strip k))
    (W : Set X) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (above : Bool) (chart : ℝ × ℝ → X), IsOpenEmbedding chart ∧
      range chart ⊆ relativeInterior Γ Y ∩ W ∧ chart (0, 0) = x ∧
      chart ⁻¹' assignedRelativeSide E Q.strip Q.fill Q.empty = cornerSide above abs := by
  obtain ⟨above, chart, _, hc, hRange, hOrigin, hSide, _⟩ :=
    finiteCut_regularClosingStrips_contact_corner_chart_lipschitz Δ F hs hd z hz Q hE hQ
      k hk hxOld hxStrip W hW hxW
  exact ⟨above, chart, hc, hRange, hOrigin, hSide⟩

/-- All physical contacts of the regular closing strips admit a finite
family of disjoint interior corner charts. The charts read the regularized
assigned side directly, which is the side to which local rounding applies. -/
theorem finiteCut_regularClosingStrips_disjoint_corner_charts {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε) (hE : SmoothRelativeCut Γ Y E)
    (hQ : RegularClosingStrips Δ F hs hd z hz Q R) :
    let S := frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
      ⋃ k ∈ Q.empty, frontier (Q.strip k))
    ∃ (n : ℕ) (contact : Fin n ≃ S) (above : Fin n → Bool)
      (chart : Fin n → ℝ × ℝ → X),
      (∀ i, IsOpenEmbedding (chart i) ∧ range (chart i) ⊆ relativeInterior Γ Y ∧
        chart i (0, 0) = (contact i).val ∧
        chart i ⁻¹' interior (closure (assignedRelativeSide E Q.strip Q.fill Q.empty)) =
          cornerSide (above i) abs) ∧
      Pairwise (fun i j => Disjoint (range (chart i)) (range (chart j))) := by
  obtain ⟨n, contact, above, chart, _, hCharts, hDisjoint⟩ :=
    finiteCut_regularClosingStrips_disjoint_corner_charts_lipschitz Δ F hs hd z hz Q hE hQ
  refine ⟨n, contact, above, chart, ?_, hDisjoint⟩
  intro j
  obtain ⟨hOpen, hInside, hOrigin, hCorner, _⟩ := hCharts j
  exact ⟨hOpen, hInside, hOrigin, hCorner⟩

/-- The actual regular strips supply all metric corner charts and a rounded
side with compact internal frontier and the stated original budgets. -/
theorem finiteCut_round_assigned_side_smooth_charts
    [IsFiniteMeasure (canonicalArea Γ Y)] {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hE : SmoothRelativeCut Γ Y E) (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    (hε : 0 < ε) :
    let D := assignedRelativeSide E Q.strip Q.fill Q.empty
    let S := frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
      ⋃ k ∈ Q.empty, frontier (Q.strip k))
    ∃ (n : ℕ) (contact : Fin n ≃ S) (above : Fin n → Bool)
      (chart : Fin n → ℝ × ℝ → X) (A extra changed : Set X),
      (∀ j, IsOpenEmbedding (chart j) ∧ range (chart j) ⊆ relativeInterior Γ Y ∧
        chart j (0, 0) = (contact j).val ∧ SmoothPhysicalCornerChart Δ F z (chart j)) ∧
      Pairwise (fun i j => Disjoint (range (chart i)) (range (chart j))) ∧
      IsOpen A ∧ interior (closure A) = A ∧ IsCompact (frontier A) ∧
      frontier A ⊆ relativeInterior Γ Y ∧
      (∀ i, ∃ t > 0, chart i ⁻¹' A = cornerSide (above i) (roundedCorner t)) ∧
      frontier A ⊆ frontier D ∪ extra ∧
      (A \ D) ∪ (D \ A) ⊆ changed ∧
      (Measure.hausdorffMeasure 1 : Measure X) extra ≤ ENNReal.ofReal ε ∧
      (canonicalArea Γ Y).real changed ≤ ε := by
  obtain ⟨n, contact, above, chart, L, hCharts, hDisjoint⟩ :=
    finiteCut_regularClosingStrips_disjoint_corner_charts_smooth Δ F hs hd z hz Q hE hQ
  obtain ⟨A, extra, changed, hOpen, hReg, hCompact, hInside, hLocal, hFront, hDiff, hLen, hArea⟩ :=
    finiteCut_round_assigned_side_in_corner_charts Δ F hs hd z hz Q hE hQ chart above
      (fun i => (hCharts i).1) (fun i => (hCharts i).2.1) hDisjoint
      (fun i => (hCharts i).2.2.2.1) L (fun i => (hCharts i).2.2.2.2.1) hε
  exact ⟨n, contact, above, chart, A, extra, changed,
    fun i => ⟨(hCharts i).1, (hCharts i).2.1, (hCharts i).2.2.1, (hCharts i).2.2.2.2.2⟩,
    hDisjoint,
    hOpen, hReg, hCompact, hInside, hLocal, hFront, hDiff, hLen, hArea⟩

/-- The actual regular strips supply all metric corner charts and a rounded
side with compact internal frontier and the stated original budgets. -/
theorem finiteCut_round_assigned_side
    [IsFiniteMeasure (canonicalArea Γ Y)] {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hE : SmoothRelativeCut Γ Y E) (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    (hε : 0 < ε) :
    let D := assignedRelativeSide E Q.strip Q.fill Q.empty
    let S := frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
      ⋃ k ∈ Q.empty, frontier (Q.strip k))
    ∃ (n : ℕ) (contact : Fin n ≃ S) (above : Fin n → Bool)
      (chart : Fin n → ℝ × ℝ → X) (A extra changed : Set X),
      (∀ j, IsOpenEmbedding (chart j) ∧ range (chart j) ⊆ relativeInterior Γ Y ∧
        chart j (0, 0) = (contact j).val) ∧
      Pairwise (fun i j => Disjoint (range (chart i)) (range (chart j))) ∧
      IsOpen A ∧ interior (closure A) = A ∧ IsCompact (frontier A) ∧
      frontier A ⊆ relativeInterior Γ Y ∧
      (∀ i, ∃ t > 0, chart i ⁻¹' A = cornerSide (above i) (roundedCorner t)) ∧
      frontier A ⊆ frontier D ∪ extra ∧
      (A \ D) ∪ (D \ A) ⊆ changed ∧
      (Measure.hausdorffMeasure 1 : Measure X) extra ≤ ENNReal.ofReal ε ∧
      (canonicalArea Γ Y).real changed ≤ ε := by
  obtain ⟨n, contact, above, chart, A, extra, changed, hCharts, hDisjoint,
    hOpen, hReg, hCompact, hInside, hLocal, hFront, hDiff, hLen, hArea⟩ :=
    finiteCut_round_assigned_side_smooth_charts Δ F hs hd z hz Q hE hQ hε
  exact ⟨n, contact, above, chart, A, extra, changed,
    fun i => ⟨(hCharts i).1, (hCharts i).2.1, (hCharts i).2.2.1⟩, hDisjoint,
    hOpen, hReg, hCompact, hInside, hLocal, hFront, hDiff, hLen, hArea⟩

end WP.Spectral.RelativeGeodesic
