import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCornerSideCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Alignment of a physical signed Fermi radius and an interface graph in
a chart whose domain is all of the model plane. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric Filter _root_.Topology
open scoped NNReal

private def signedGraphCoordinates (r σ : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (hσ : σ * σ = 1) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (σ * (r + q.1), g (r + q.1) + q.2)
  invFun q := (σ * q.1 - r, q.2 - g (σ * q.1))
  left_inv q := by
    have hr : σ * (σ * (r + q.1)) = r + q.1 := by rw [← mul_assoc, hσ, one_mul]
    apply Prod.ext <;> dsimp <;> rw [hr] <;> ring
  right_inv q := by
    have hr : r + (σ * q.1 - r) = σ * q.1 := by ring
    apply Prod.ext <;> dsimp <;> rw [hr]
    · rw [← mul_assoc, hσ, one_mul]
    · ring
  continuous_toFun := by
    have hf : Continuous (fun q : ℝ × ℝ => r + q.1) := continuous_const.add continuous_fst
    exact (continuous_const.mul hf).prodMk ((hg.comp hf).add continuous_snd)
  continuous_invFun := by
    have hf : Continuous (fun q : ℝ × ℝ => σ * q.1) := continuous_const.mul continuous_fst
    exact (hf.sub continuous_const).prodMk (continuous_snd.sub (hg.comp hf))

private theorem isOpenEmbedding_arctan : IsOpenEmbedding Real.arctan :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding

/-- A local signed radial graph can be rectified inside any open neighborhood
of its specified physical lift, retaining the sign of the seam-distance
difference and flattening the old graph. -/
theorem exists_aligned_signed_graph_coordinates_contDiff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r σ : ℝ} (hσ : σ * σ = 1) {g : ℝ → ℝ} (hg : ContDiffAt ℝ (⊤ : ℕ∞) g r)
    (hCenter : (σ * r, g r) ∈ U) :
    ∃ (ρ : ℝ) (e : (ℝ × ℝ) → U), 0 < ρ ∧ IsOpenEmbedding e ∧
      e (0, 0) = ⟨(σ * r, g r), hCenter⟩ ∧
      (∀ q, (e q).val =
        (σ * (r + ρ * Real.arctan q.1), g (r + ρ * Real.arctan q.1) + ρ * Real.arctan q.2)) ∧
      (∀ q, σ * (e q).val.1 < r ↔ q.1 < 0) ∧
      (∀ q, (e q).val.2 = g (σ * (e q).val.1) ↔ q.2 = 0) ∧
      ContDiff ℝ 1 (fun q => (e q).val) := by
  obtain ⟨A, hA, hgA⟩ := hg.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp hA
  let l := r - δ / 2
  let u := r + δ / 2
  have hBounds : l ≤ u := by dsimp [l, u]; linarith
  have hI : Icc l u ⊆ A := by
    intro q hq
    apply hδA
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hLo : r - δ / 2 ≤ q := hq.1
    have hHi : q ≤ r + δ / 2 := hq.2
    exact ⟨by linarith, by linarith⟩
  let cap (q : ℝ) := min (max l q) u
  have hcap (q : ℝ) : cap q ∈ Icc l u :=
    ⟨le_min (le_max_left l q) hBounds, min_le_right _ _⟩
  have hcapEq {q : ℝ} (hq : q ∈ Icc l u) : cap q = q := by
    dsimp [cap]
    rw [max_eq_right hq.1, min_eq_left hq.2]
  let G := g ∘ cap
  have hG : Continuous G := (hgA.continuousOn.mono hI).comp_continuous
    ((continuous_const.max continuous_id).min continuous_const) hcap
  have hr : r ∈ Icc l u := by
    exact ⟨by dsimp [l]; linarith, by dsimp [u]; linarith⟩
  let H := signedGraphCoordinates r σ hG hσ
  have hH0 : H (0, 0) = (σ * r, g r) := by
    change (σ * (r + 0), g (cap (r + 0)) + 0) = _
    rw [add_zero, add_zero, hcapEq hr]
  have h0 : ((0, 0) : ℝ × ℝ) ∈ H ⁻¹' U := by
    change H (0, 0) ∈ U
    rwa [hH0]
  obtain ⟨η, hη, hηU⟩ :=
    Metric.isOpen_iff.mp (hU.preimage H.continuous) (0, 0) h0
  let b := min η (δ / 2)
  have hb : 0 < b := lt_min hη (by positivity)
  let ρ := b / (Real.pi / 2)
  have hρ : 0 < ρ := div_pos hb (by positivity)
  let c (t : ℝ) := ρ * Real.arctan t
  have hc : IsOpenEmbedding c :=
    (Homeomorph.mulLeft₀ ρ hρ.ne').isOpenEmbedding.comp isOpenEmbedding_arctan
  have hSmall (t : ℝ) : |c t| < b := by
    have hArc : |Real.arctan t| < Real.pi / 2 := abs_lt.mpr (Real.arctan_mem_Ioo t)
    calc
      |c t| = ρ * |Real.arctan t| := by rw [show c t = ρ * Real.arctan t from rfl,
        abs_mul, abs_of_pos hρ]
      _ < ρ * (Real.pi / 2) := mul_lt_mul_of_pos_left hArc hρ
      _ = b := div_mul_cancel₀ _ (by positivity : Real.pi / 2 ≠ 0)
  let C (q : ℝ × ℝ) := (c q.1, c q.2)
  have hC : IsOpenEmbedding C := hc.prodMap hc
  have hHU (q : ℝ × ℝ) : H (C q) ∈ U := by
    apply hηU
    change dist (C q) ((0, 0) : ℝ × ℝ) < η
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    change |c q.1 - 0| < η ∧ |c q.2 - 0| < η
    rw [sub_zero, sub_zero]
    exact ⟨(hSmall q.1).trans_le (min_le_left _ _), (hSmall q.2).trans_le (min_le_left _ _)⟩
  let e (q : ℝ × ℝ) : U := ⟨H (C q), hHU q⟩
  have he : IsOpenEmbedding e :=
    IsOpenEmbedding.of_comp e hU.isOpenEmbedding_subtypeVal (H.isOpenEmbedding.comp hC)
  have hmem (q : ℝ × ℝ) : r + c q.1 ∈ Icc l u := by
    have he' := abs_lt.mp ((hSmall q.1).trans_le (min_le_right η (δ / 2)))
    exact ⟨by dsimp [l]; linarith [he'.1], by dsimp [u]; linarith [he'.2]⟩
  have hFormula (q : ℝ × ℝ) :
      (e q).val = (σ * (r + c q.1), g (r + c q.1) + c q.2) := by
    change (σ * (r + c q.1), g (cap (r + c q.1)) + c q.2) = _
    rw [hcapEq (hmem q)]
  have hcDiff : ContDiff ℝ 1 c := contDiff_const.mul Real.contDiff_arctan
  have hRad : ContDiff ℝ 1 (fun q : ℝ × ℝ => r + c q.1) :=
    contDiff_const.add (hcDiff.comp contDiff_fst)
  have hGraph : ContDiff ℝ 1 (fun q : ℝ × ℝ => g (r + c q.1)) :=
    contDiffOn_univ.mp ((hgA.mono hI).comp hRad.contDiffOn (fun q _ => hmem q))
  have hDiff : ContDiff ℝ 1 (fun q => (e q).val) := by
    rw [funext hFormula]
    exact (contDiff_const.mul hRad).prodMk (hGraph.add (hcDiff.comp contDiff_snd))
  have hc0 : c 0 = 0 := by simp [c]
  have hcStrict : StrictMono c := by
    intro v w hvw
    exact mul_lt_mul_of_pos_left (Real.arctan_strictMono hvw) hρ
  refine ⟨ρ, e, hρ, he, ?_, hFormula, ?_, ?_, hDiff⟩
  · apply Subtype.ext
    simp only [hFormula, hc0, add_zero]
  · intro q
    rw [hFormula]
    change σ * (σ * (r + c q.1)) < r ↔ q.1 < 0
    rw [← mul_assoc, hσ, one_mul]
    have hCmp : r + c q.1 < r ↔ c q.1 < 0 := by
      constructor <;> intro h <;> linarith
    exact hCmp.trans (by simpa only [hc0] using hcStrict.lt_iff_lt (a := q.1) (b := 0))
  · intro q
    rw [hFormula]
    change g (r + c q.1) + c q.2 = g (σ * (σ * (r + c q.1))) ↔ q.2 = 0
    rw [← mul_assoc, hσ, one_mul, add_eq_left]
    simpa only [hc0] using hcStrict.injective.eq_iff (a := q.2) (b := 0)

/-- A local signed radial graph can be rectified inside any open neighborhood
of its specified physical lift, retaining the sign of the seam-distance
difference and flattening the old graph. -/
theorem exists_aligned_signed_graph_coordinates {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r σ : ℝ} (hσ : σ * σ = 1) {g : ℝ → ℝ} (hg : ContDiffAt ℝ (⊤ : ℕ∞) g r)
    (hCenter : (σ * r, g r) ∈ U) :
    ∃ (ρ : ℝ) (e : (ℝ × ℝ) → U), 0 < ρ ∧ IsOpenEmbedding e ∧
      e (0, 0) = ⟨(σ * r, g r), hCenter⟩ ∧
      (∀ q, (e q).val =
        (σ * (r + ρ * Real.arctan q.1), g (r + ρ * Real.arctan q.1) + ρ * Real.arctan q.2)) ∧
      (∀ q, σ * (e q).val.1 < r ↔ q.1 < 0) ∧
      ∀ q, (e q).val.2 = g (σ * (e q).val.1) ↔ q.2 = 0 := by
  obtain ⟨ρ, e, hρ, he, hCenter', hCoordinates, hRadius, hGraph, _⟩ :=
    exists_aligned_signed_graph_coordinates_contDiff hU hσ hg hCenter
  exact ⟨ρ, e, hρ, he, hCenter', hCoordinates, hRadius, hGraph⟩

/-- The radius and old interface graph in a physical open chart produce
the exact corner chart for the associated fill or empty operation. -/
theorem exists_corner_chart_of_signed_radial_graph_with_coordinates {X : Type*} [TopologicalSpace X]
    {D V : Set X} (hD : IsOpen D) (hReg : interior (closure D) = D)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r σ : ℝ} (hσ : σ * σ = 1) {g : ℝ → ℝ} (hg : ContDiffAt ℝ (⊤ : ℕ∞) g r)
    (hCenter : (σ * r, g r) ∈ U) (physical : U → X) (hPhysical : IsOpenEmbedding physical)
    (hOld : ∀ q : U, physical q ∈ frontier D ↔ q.val.2 = g (σ * q.val.1))
    (hStrip : ∀ q : U, physical q ∈ V ↔ σ * q.val.1 < r)
    (fill : Bool) :
    ∃ e : ℝ × ℝ → X, IsOpenEmbedding e ∧ range e ⊆ range physical ∧
      e (0, 0) = physical ⟨(σ * r, g r), hCenter⟩ ∧
      e ⁻¹' (if fill then D ∪ V else D \ closure V) = cornerSide (!fill) abs ∧
      ∃ (ρ τ : ℝ) (param : ℝ × ℝ → U), 0 < ρ ∧ (τ = 1 ∨ τ = -1) ∧
        e = physical ∘ param ∧ IsOpenEmbedding param ∧
        ContDiff ℝ 1 (fun q => (param q).val) ∧
        ∀ q, let u := r + ρ * Real.arctan ((q.2 + q.1) / 2)
             (param q).val = (σ * u, g u + ρ * Real.arctan (τ * ((q.2 - q.1) / 2))) := by
  obtain ⟨ρ, a, hρ, ha, haCenter, haFormula, haR, haG, haDiff⟩ :=
    exists_aligned_signed_graph_coordinates_contDiff hU hσ hg hCenter
  let chart := physical ∘ a
  have hc : IsOpenEmbedding chart := hPhysical.comp ha
  have hFront : frontier (chart ⁻¹' D) = {p | p.2 = (0 : ℝ)} := by
    rw [← hc.isOpenMap.preimage_frontier_eq_frontier_preimage hc.continuous]
    exact Set.ext fun p => (hOld (a p)).trans (haG p)
  have hDPre : interior (closure (chart ⁻¹' D)) = chart ⁻¹' D := by
    rw [← hc.isOpenMap.preimage_closure_eq_closure_preimage hc.continuous,
      ← hc.isOpenMap.preimage_interior_eq_interior_preimage hc.continuous, hReg]
  have hVPre : chart ⁻¹' V = {p | p.1 < (0 : ℝ)} :=
    Set.ext fun p => (hStrip (a p)).trans (haR p)
  obtain ⟨above, hSide⟩ : ∃ above : Bool, chart ⁻¹' D = cornerSide above (fun _ => 0) := by
    rcases regularOpen_eq_one_side_of_graph (g := fun _ => 0) continuous_const
      (hD.preimage hc.continuous) hDPre hFront with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨e, he, hRange, hPoint, hShape, τ, hτ, hFormula⟩ :=
    exists_corner_chart_of_graph_and_strip_with_coordinates
      (g := fun _ => 0) continuous_const 0 above fill chart hc hSide hVPre
  let T (q : ℝ × ℝ) := ((q.2 + q.1) / 2, τ * ((q.2 - q.1) / 2))
  have hT : ContDiff ℝ 1 T :=
    ((contDiff_snd.add contDiff_fst).div_const _).prodMk
      (contDiff_const.mul ((contDiff_snd.sub contDiff_fst).div_const _))
  have hFactor : e = chart ∘ T := by
    funext q
    simpa only [T, Function.comp_apply, zero_add] using hFormula q
  have hTEmb : IsOpenEmbedding T := IsOpenEmbedding.of_comp T hc (hFactor ▸ he)
  let param := a ∘ T
  have hEq : e = physical ∘ param := hFactor
  refine ⟨e, he, ?_, hPoint.trans (congrArg physical haCenter), hShape, ρ, τ, param, hρ, hτ,
    hEq, ha.comp hTEmb, haDiff.comp hT, ?_⟩
  · rw [hRange]
    rintro _ ⟨q, rfl⟩
    exact mem_range_self (a q)
  · intro q
    exact haFormula (T q)

/-- The radius and old interface graph in a physical open chart produce
the exact corner chart for the associated fill or empty operation. -/
theorem exists_corner_chart_of_signed_radial_graph {X : Type*} [TopologicalSpace X]
    {D V : Set X} (hD : IsOpen D) (hReg : interior (closure D) = D)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r σ : ℝ} (hσ : σ * σ = 1) {g : ℝ → ℝ} (hg : ContDiffAt ℝ (⊤ : ℕ∞) g r)
    (hCenter : (σ * r, g r) ∈ U) (physical : U → X) (hPhysical : IsOpenEmbedding physical)
    (hOld : ∀ q : U, physical q ∈ frontier D ↔ q.val.2 = g (σ * q.val.1))
    (hStrip : ∀ q : U, physical q ∈ V ↔ σ * q.val.1 < r)
    (fill : Bool) :
    ∃ e : ℝ × ℝ → X, IsOpenEmbedding e ∧ range e ⊆ range physical ∧
      e (0, 0) = physical ⟨(σ * r, g r), hCenter⟩ ∧
      e ⁻¹' (if fill then D ∪ V else D \ closure V) = cornerSide (!fill) abs := by
  obtain ⟨e, he, hRange, hPoint, hShape, _⟩ :=
    exists_corner_chart_of_signed_radial_graph_with_coordinates
      hD hReg hU hσ hg hCenter physical hPhysical hOld hStrip fill
  exact ⟨e, he, hRange, hPoint, hShape⟩

/-- A Lipschitz physical Fermi chart and its aligned corner coordinates give
a Lipschitz corner chart on the compact box used for smoothing. -/
theorem exists_corner_chart_of_signed_radial_graph_lipschitz_with_coordinates {X : Type*} [MetricSpace X]
    {D V : Set X} (hD : IsOpen D) (hReg : interior (closure D) = D)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r σ : ℝ} (hσ : σ * σ = 1) {g : ℝ → ℝ} (hg : ContDiffAt ℝ (⊤ : ℕ∞) g r)
    (hCenter : (σ * r, g r) ∈ U) (physical : U → X) (hPhysical : IsOpenEmbedding physical)
    {C : ℝ≥0} (hPhysicalLip : LipschitzWith C physical)
    (hOld : ∀ q : U, physical q ∈ frontier D ↔ q.val.2 = g (σ * q.val.1))
    (hStrip : ∀ q : U, physical q ∈ V ↔ σ * q.val.1 < r)
    (fill : Bool) :
    ∃ (e : ℝ × ℝ → X) (L : ℝ≥0), IsOpenEmbedding e ∧ range e ⊆ range physical ∧
      e (0, 0) = physical ⟨(σ * r, g r), hCenter⟩ ∧
      e ⁻¹' (if fill then D ∪ V else D \ closure V) = cornerSide (!fill) abs ∧
      LipschitzOnWith L e (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
      ∃ (ρ τ : ℝ) (param : ℝ × ℝ → U), 0 < ρ ∧ (τ = 1 ∨ τ = -1) ∧
        e = physical ∘ param ∧ IsOpenEmbedding param ∧
        ∀ q, let u := r + ρ * Real.arctan ((q.2 + q.1) / 2)
             (param q).val = (σ * u, g u + ρ * Real.arctan (τ * ((q.2 - q.1) / 2))) := by
  obtain ⟨e, he, hRange, hPoint, hShape, ρ, τ, param, hρ, hτ, hEq, hEmb, hDiff, hCoords⟩ :=
    exists_corner_chart_of_signed_radial_graph_with_coordinates
      hD hReg hU hσ hg hCenter physical hPhysical hOld hStrip fill
  let B := (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ))
  have hConvex : Convex ℝ B := convex_Icc .. |>.prod (convex_Icc ..)
  have hCompact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L, hL⟩ := (hDiff.contDiffOn (s := B)).exists_lipschitzOnWith
    (by simp) hConvex hCompact
  have hParam : LipschitzOnWith L param B :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => hL.dist_le_mul x hx y hy
  refine ⟨e, C * L, he, hRange, hPoint, hShape, ?_, ρ, τ, param, hρ, hτ,
    hEq, hEmb, hCoords⟩
  rw [hEq]
  exact hPhysicalLip.comp_lipschitzOnWith hParam

/-- A Lipschitz physical Fermi chart and its aligned corner coordinates give
a Lipschitz corner chart on the compact box used for smoothing. -/
theorem exists_corner_chart_of_signed_radial_graph_lipschitz {X : Type*} [MetricSpace X]
    {D V : Set X} (hD : IsOpen D) (hReg : interior (closure D) = D)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {r σ : ℝ} (hσ : σ * σ = 1) {g : ℝ → ℝ} (hg : ContDiffAt ℝ (⊤ : ℕ∞) g r)
    (hCenter : (σ * r, g r) ∈ U) (physical : U → X) (hPhysical : IsOpenEmbedding physical)
    {C : ℝ≥0} (hPhysicalLip : LipschitzWith C physical)
    (hOld : ∀ q : U, physical q ∈ frontier D ↔ q.val.2 = g (σ * q.val.1))
    (hStrip : ∀ q : U, physical q ∈ V ↔ σ * q.val.1 < r)
    (fill : Bool) :
    ∃ (e : ℝ × ℝ → X) (L : ℝ≥0), IsOpenEmbedding e ∧ range e ⊆ range physical ∧
      e (0, 0) = physical ⟨(σ * r, g r), hCenter⟩ ∧
      e ⁻¹' (if fill then D ∪ V else D \ closure V) = cornerSide (!fill) abs ∧
      LipschitzOnWith L e (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  obtain ⟨e, L, he, hRange, hPoint, hShape, hLip, _⟩ :=
    exists_corner_chart_of_signed_radial_graph_lipschitz_with_coordinates
      hD hReg hU hσ hg hCenter physical hPhysical hPhysicalLip hOld hStrip fill
  exact ⟨e, L, he, hRange, hPoint, hShape, hLip⟩

end WP.Spectral.RelativeGeodesic
