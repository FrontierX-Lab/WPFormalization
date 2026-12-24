import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutClosingExecution
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeamLength
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTwoArcCharge
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualBoundaryMetricTube
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualCallerRadialSign
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualCallerCellL2
import Papers.WP.Proof.Geometry.ActualFiniteCutEvenBoundaryCollars

/-! Thin inward strips for Lemma M.1 on the intrinsic closed cut, with
relative-open sides and the original cuff length normalization. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace WP.Spectral.RelativeGeodesic

open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.CollarInflation

private theorem eventually_relative_parallel_seam_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (A : SL(2, ℝ)) (ell : ℝ) (hell : 0 < ell)
    (φ : ℝ × ℝ → Space Γ C) (hφ : Continuous φ)
    (D : Set (Space Γ C)) (hD : IsOpen D)
    (hNull : volume (stripAngularTrace φ (frontier D) 0) = 0)
    (τ ρ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0))
    (hcoord : ∀ j θ, (φ (τ j, θ)).val = actualFermiMap Γ A ell (ρ j, θ))
    (hcosh : ∀ j, Real.cosh (ρ j) = Real.cosh (τ j)) :
    ∃ E : Set (Space Γ C), (E = Dᶜ ∨ E = closure D) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
          ((fun θ : ℝ => φ (τ j, θ)) '' stripAngularTrace φ E (τ j)) ≤
          ENNReal.ofReal (ell / 2 + ε) := by
  let U := stripAngularTrace φ D 0
  have hU : MeasurableSet U := measurableSet_Ico.inter
    (hD.preimage (hφ.comp (continuous_const.prodMk continuous_id))).measurableSet
  have hcompl : Ico (0 : ℝ) 1 \ U = stripAngularTrace φ Dᶜ 0 := by
    ext θ
    constructor
    · rintro ⟨hθ, hn⟩
      exact ⟨hθ, fun h => hn ⟨hθ, h⟩⟩
    · rintro ⟨hθ, hn⟩
      exact ⟨hθ, fun h => hn h.2⟩
  obtain ⟨S, hS, _, _, hhalf, _, _⟩ := shorter_fermi_trace Γ A ell hell U hU inter_subset_left
  obtain ⟨hfill, hempty⟩ :=
    tendsto_fermiParallelTraceLength_surgery_seams φ hφ D hD hNull ell hell.le τ hτ
  have hlen (E : Set (Space Γ C)) (j : ℕ) :
      (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
        ((fun θ : ℝ => φ (τ j, θ)) '' stripAngularTrace φ E (τ j)) ≤
        ENNReal.ofReal (fermiParallelTraceLength ell (τ j) (stripAngularTrace φ E (τ j))) := by
    let T := stripAngularTrace φ E (τ j)
    have heq : (Subtype.val : Space Γ C → OrbitSurface Γ) ''
        ((fun θ : ℝ => φ (τ j, θ)) '' T) =
        (fun θ : ℝ => actualFermiMap Γ A ell (ρ j, θ)) '' T := by
      rw [image_image]
      exact EqOn.image_eq (fun θ _ => hcoord j θ)
    have hiso : Isometry (Subtype.val : Space Γ C → OrbitSurface Γ) := isometry_subtype_coe
    rw [← hiso.hausdorffMeasure_image (Or.inl (by norm_num : 0 ≤ (1 : ℝ))), heq]
    have hbound := actual_fermi_parallel_hausdorff_le Γ A ell (ρ j) hell.le T
      inter_subset_left
    rwa [fermiParallelTraceLength_eq ell _ hell.le, hcosh j,
      ← fermiParallelTraceLength_eq ell _ hell.le] at hbound
  rcases hS with rfl | hS
  · refine ⟨closure D, Or.inr rfl, fun ε hε => ?_⟩
    filter_upwards [hempty.eventually_lt_const
      (hhalf.trans_lt (lt_add_of_pos_right _ hε))] with j hj
    exact (hlen (closure D) j).trans (ENNReal.ofReal_le_ofReal hj.le)
  · rw [hS, hcompl] at hhalf
    refine ⟨Dᶜ, Or.inl rfl, fun ε hε => ?_⟩
    filter_upwards [hfill.eventually_lt_const
      (hhalf.trans_lt (lt_add_of_pos_right _ hε))] with j hj
    exact (hlen Dᶜ j).trans (ENNReal.ofReal_le_ofReal hj.le)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "K" => ConnectedComponents (boundary Γ C)
local notation "i" k:max => boundaryComponentLift Δ F hs hd z hz k
local notation "e" k:max => actualCutLiftFermiChart Δ (i k).val.1.val (i k).val.2
local notation "ell" k:max => finiteCutBoundaryPeriod Δ F hs hd z hz k
local notation "width" k:max => Real.arsinh (1 / Real.sinh (ell k / 2))
local notation "cuff" k:max => OrbitSurface.projection Γ '' axisLift Δ (i k).val.1.val (i k).val.2

/-- Inside the standard collar the metric distance to the whole actual
physical cuff equals the absolute Fermi radius. -/
theorem finiteCut_cuff_distance_eq_radial (k : K) (p : ℝ × ℝ) (hp : |p.1| < width k) :
    infDist (OrbitSurface.projection Γ ((e k).symm p)) (cuff k) = |p.1| := by
  let π := OrbitSurface.projection Γ
  let q := π ((e k).symm p)
  let d := infDist q (cuff k)
  have htube (r : ℝ) :
      π '' ((e k).symm '' {v : ℝ × ℝ | |v.1| < r}) = {x | infDist x (cuff k) < r} :=
    actual_child_lift_tube_image Δ F z (i k).val.1.val (i k).val.2 r
  apply le_antisymm
  · by_contra! h
    let r := (|p.1| + d) / 2
    have hpr : |p.1| < r := by dsimp [r]; linarith
    have hqd : q ∈ {x | infDist x (cuff k) < r} :=
      (htube r).subset ⟨_, ⟨p, hpr, rfl⟩, rfl⟩
    change d < r at hqd
    dsimp [r] at hqd
    linarith
  · by_contra! h
    have hq : q ∈ {x | infDist x (cuff k) < |p.1|} := h
    obtain ⟨_, ⟨q', hq', rfl⟩, he⟩ := (htube |p.1|).symm.subset hq
    change |q'.1| < |p.1| at hq'
    let R := (|p.1| + width k) / 2
    have hpr : |p.1| < R := by dsimp [R]; linarith
    have hRw : R < width k := by dsimp [R]; linarith
    have hw : ∀ a ∈ Icc (-R) R,
        |a| < Real.arsinh (1 / Real.sinh (Classes.length Δ (i k).val.1.val / 2)) :=
      fun _ ha => (abs_le.mpr ha).trans_lt hRw
    have hrad := actual_caller_periodic_values_on_band_fibre Δ F hs hd z hz
      (i k).val.1.val (i k).val.1.property (i k).val.2 (i k).property (-R) R hw
      (fun v => (v.1 : ℂ)) (fun _ _ => rfl) q' p (abs_le.mp (hq'.trans hpr).le)
      (abs_le.mp hpr.le) he
    exact hq'.ne (congrArg abs (Complex.ofReal_injective hrad))

/-- The seam and area bounds can be met along any positive sequence of radii
converging to zero within the embedded collar. -/
theorem finiteCut_boundary_thin_strip_choice_of_radii (k : K) (D : Set X) (hD : IsOpen D)
    (hFinite : (frontier D \ relativeInterior Γ C).Finite) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0))
    (hτsmall : ∀ n, 0 < τ n ∧ τ n < width k) :
    ∃ (n : ℕ) (r : ℝ) (s : Set X) (fill : Bool), r = τ n ∧ 0 < r ∧ r < width k ∧ r < R ∧
      IsOpen s ∧ s = {x | infDist x.val (cuff k) < r} ∧ IsCompact (frontier s) ∧
      frontier s ⊆ relativeInterior Γ C ∧ (canonicalArea Γ C).real (closure s) ≤ ε ∧
      (Measure.hausdorffMeasure 1 : Measure X) (if fill then frontier s \ D
        else frontier s ∩ closure D) ≤ ENNReal.ofReal (ell k / 2 + ε) := by
  let w := width k
  let chart := e k
  let η := i k
  let axis := cuff k
  let π := OrbitSurface.projection Γ
  let μ := canonicalArea Γ C
  have hInv := pieceDomain_invariant Δ F z
  have hClosed := pieceDomain_closed Δ F z
  have hell : 0 < ell k := finiteCutBoundaryPeriod_pos Δ F hs hd z hz k
  have hw : 0 < w := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (div_pos hell (by norm_num))))
  have hhalf :
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (∀ t ∈ Icc 0 w, ∀ θ, chart.symm (σ * t, θ) ∈ C) ∧
        ∀ p : ℝ × ℝ, chart.symm p ∈ C → 0 ≤ σ * p.1 := by
    rcases actual_native_boundary_inward_half Δ F hs hd z hz k w hw le_rfl with h | h
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · intro t ht θ
        exact h.2 ⟨(t, θ), ⟨ht, mem_univ _⟩, by simp [chart]⟩
      · intro p hp
        have hsigned := actual_closed_caller_radial_nonneg Δ F z η.val.1.val
          η.val.1.property η.val.2 (chart.symm (w / 2, 0)) h.1
          (by change 0 < (chart (chart.symm (w / 2, 0))).1; rw [chart.apply_symm_apply]; linarith)
          _ hp
        change 0 ≤ (chart (chart.symm p)).1 at hsigned
        simpa only [one_mul, chart.apply_symm_apply] using hsigned
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · intro t ht θ
        exact h.2 ⟨(-t, θ), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, mem_univ _⟩, by simp [chart]⟩
      · intro p hp
        have hsigned := actual_closed_caller_radial_nonpos Δ F z η.val.1.val
          η.val.1.property η.val.2 (chart.symm (-w / 2, 0)) h.1
          (by change (chart (chart.symm (-w / 2, 0))).1 < 0; rw [chart.apply_symm_apply]; linarith)
          _ hp
        change (chart (chart.symm p)).1 ≤ 0 at hsigned
        simpa only [neg_one_mul, chart.apply_symm_apply, neg_nonneg] using hsigned
  obtain ⟨σ, hσ, hInward, hSign⟩ := hhalf
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs (a : ℝ) : |σ * a| = |a| := by rcases hσ with rfl | rfl <;> simp
  have hCosh (a : ℝ) : Real.cosh (σ * a) = Real.cosh a := by
    rcases hσ with rfl | rfl <;> simp
  let cap (r : ℝ) := min (max 0 r) w
  have hcap (r : ℝ) : cap r ∈ Icc 0 w :=
    ⟨le_min (le_max_left _ _) hw.le, min_le_right _ _⟩
  have hcapEq {r : ℝ} (hr : r ∈ Icc 0 w) : cap r = r := by
    dsimp [cap]
    rw [max_eq_right hr.1, min_eq_left hr.2]
  let φ (p : ℝ × ℝ) : X :=
    ⟨π (chart.symm (σ * cap p.1, p.2)), ⟨_, hInward (cap p.1) (hcap p.1) p.2, rfl⟩⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact (OrbitSurface.continuous_projection Γ).comp (chart.symm.continuous.comp
      ((continuous_const.mul ((continuous_const.max continuous_fst).min continuous_const)).prodMk
        continuous_snd))
  have hInject {a : ℝ} (ha : |a| < w) : InjOn (fun θ => π (chart.symm (a, θ))) (Ico 0 1) := by
    intro θ hθ ψ hψ he
    have hB : ∀ b ∈ Icc a a, |b| < w := fun b hb => (le_antisymm hb.2 hb.1).symm ▸ ha
    have hins := actual_child_lift_closed_cell_projection_inj Δ F z η.val.1.val η.val.2
      (hs η.val.1.val η.val.1.property) a a hB
    have hu := hins
      ⟨(a, θ), ⟨⟨le_rfl, le_rfl⟩, hθ⟩, rfl⟩
      ⟨(a, ψ), ⟨⟨le_rfl, le_rfl⟩, hψ⟩, rfl⟩ he
    exact congrArg Prod.snd (chart.symm.injective hu)
  have hNull : volume (stripAngularTrace φ (frontier D) 0) = 0 := by
    apply Set.Finite.measure_zero
    have hWaist (θ : ℝ) : φ (0, θ) ∈ boundary Γ C := by
      change π (chart.symm (σ * cap 0, θ)) ∈ frontier (imageDomain Γ C)
      rw [hcapEq ⟨le_rfl, hw.le⟩, mul_zero]
      change chart.symm (0, θ) ∈ π ⁻¹' frontier (imageDomain Γ C)
      rw [preimage_frontier Γ C hInv]
      apply η.property
      exact (actualCutLiftFermiChart_zero_iff Δ η.val.1.val η.val.2 _).mp
        (congrArg Prod.fst (chart.apply_symm_apply (0, θ)))
    apply hFinite.of_injOn (f := fun θ => φ (0, θ))
    · exact fun θ ht => ⟨ht.2, (hWaist θ).2⟩
    · intro θ ht ψ hp he
      apply hInject (a := 0) (by simpa using hw) ht.1 hp.1
      have h := congrArg Subtype.val he
      simpa only [φ, hcapEq (show 0 ∈ Icc 0 w from ⟨le_rfl, hw.le⟩), mul_zero] using h
  have hτpos (n : ℕ) : 0 < τ n := (hτsmall n).1
  have hτlt (n : ℕ) : τ n < w := (hτsmall n).2
  let A := actualCutLiftFrame Δ η.val.1.val η.val.2
  have hcoord (n : ℕ) (θ : ℝ) : (φ (τ n, θ)).val =
      actualFermiMap Γ A (ell k) (σ * τ n, θ) := by
    change π (chart.symm (σ * cap (τ n), θ)) = _
    rw [hcapEq ⟨(hτpos n).le, (hτlt n).le⟩]
    exact congrArg π (actualCutLiftFermiChart_symm_frame Δ η.val.1.val η.val.2 _)
  obtain ⟨E, hE, hSeam⟩ := eventually_relative_parallel_seam_le Γ C A (ell k) hell φ hφ
    D hD hNull τ (fun n => σ * τ n) hτ hcoord (fun n => hCosh (τ n))
  have hA : Tendsto (fun n : ℕ => ell k * Real.sinh (τ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sinh_zero, mul_zero] using
      (Real.continuous_sinh.continuousAt.tendsto.comp hτ).const_mul (ell k)
  obtain ⟨n, ⟨hLen, hArea⟩, hRadius⟩ :=
    (((hSeam ε hε).and (hA.eventually_lt_const hε)).and (hτ.eventually_lt_const hR)).exists
  let r := τ n
  let s : Set X := {x | infDist x.val axis < r}
  have hr : 0 < r := hτpos n
  have hrw : r < w := hτlt n
  have hdist : Continuous (fun x : X => infDist x.val axis) :=
    (continuous_infDist_pt (s := axis)).comp continuous_subtype_val
  have hsOpen : IsOpen s := isOpen_lt hdist continuous_const
  have hcBound : closure s ⊆ {x : X | infDist x.val axis ≤ r} :=
    closure_minimal (fun x (hx : infDist x.val axis < r) =>
      show infDist x.val axis ≤ r from hx.le) (isClosed_le hdist continuous_const)
  have hCoords {x : X} (hx : infDist x.val axis ≤ r) :
      ∃ t ∈ Icc 0 r, ∃ θ ∈ Ico (0 : ℝ) 1, x = φ (t, θ) ∧ infDist x.val axis = t := by
    have hxt : x.val ∈ {y | infDist y axis < w} := hx.trans_lt hrw
    rw [← actual_child_lift_tube_image Δ F z η.val.1.val η.val.2 w] at hxt
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := hxt
    have hP : chart.symm p ∈ C := by
      rw [← preimage_imageDomain Γ C hInv]
      change π (chart.symm p) ∈ imageDomain Γ C
      exact (show π (chart.symm p) = x.val from he).symm ▸ x.property
    have hpSign := hSign p hP
    have hAbs : |p.1| = σ * p.1 := by
      rcases hσ with h | h
      · simpa [h] using abs_of_nonneg (show 0 ≤ p.1 by simpa [h] using hpSign)
      · simpa [h] using abs_of_nonpos (show p.1 ≤ 0 by simpa [h] using hpSign)
    have hDP : infDist x.val axis = |p.1| := by
      rw [← he]
      exact finiteCut_cuff_distance_eq_radial Δ F hs hd z hz k p hp
    have ht : |p.1| ∈ Icc 0 r := ⟨abs_nonneg _, hDP ▸ hx⟩
    refine ⟨|p.1|, ht, Int.fract p.2, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, hDP⟩
    apply Subtype.ext
    change x.val = π (chart.symm (σ * cap |p.1|, Int.fract p.2))
    rw [hcapEq ⟨ht.1, ht.2.trans hrw.le⟩, hAbs, ← mul_assoc, hσsq, one_mul]
    exact he.symm.trans (actual_caller_projection_normalize_angle Δ F hs hd z hz
      η.val.1.val η.val.1.property η.val.2 η.property p).symm
  have hFront (x : X) (hx : x ∈ frontier s) :
      ∃ θ ∈ Ico (0 : ℝ) 1, x = φ (r, θ) := by
    have heq : infDist x.val axis = r := le_antisymm (hcBound hx.1)
      (not_lt.mp fun h => hx.2 (hsOpen.interior_eq.symm ▸ h))
    obtain ⟨t, _ht, θ, hθ, he, ht'⟩ := hCoords heq.le
    exact ⟨θ, hθ, he.trans (congrArg (fun d => φ (d, θ)) (ht'.symm.trans heq))⟩
  have hCompact : IsCompact (frontier s) := by
    have hImg : IsCompact ((fun θ : ℝ => φ (r, θ)) '' Icc 0 1) :=
      isCompact_Icc.image (hφ.comp (continuous_const.prodMk continuous_id))
    refine hImg.of_isClosed_subset isClosed_frontier ?_
    intro x hx
    obtain ⟨θ, hθ, rfl⟩ := hFront x hx
    exact ⟨θ, Ico_subset_Icc_self hθ, rfl⟩
  have hIntern : frontier s ⊆ relativeInterior Γ C := by
    intro x hx
    obtain ⟨θ, _, rfl⟩ := hFront x hx
    change chart.symm (σ * cap r, θ) ∈ π ⁻¹' interior (imageDomain Γ C)
    rw [preimage_interior Γ C hInv, pieceDomain_interior_eq_component Δ F z hz,
      ← pieceDomain_inter_cutOpen Δ F z hz, hcapEq ⟨hr.le, hrw.le⟩]
    refine ⟨hInward r ⟨hr.le, hrw.le⟩ θ, ?_⟩
    rw [actualCutLiftFermiChart_symm]
    apply (cutOpen_invariant Δ F η.val.2 _).mpr
    apply actual_class_collar_side_mem_cutOpen Δ F hs hd η.val.1.val η.val.1.property
    · rw [hσabs, abs_of_pos hr]
      exact hrw
    · intro hzero
      have he := congrArg abs hzero
      rw [hσabs, abs_of_pos hr, abs_zero] at he
      exact hr.ne' he
  have hCover : Subtype.val '' closure s ⊆ π '' (chart.symm ''
      (Icc (min 0 (σ * r)) (max 0 (σ * r)) ×ˢ Ico 0 1)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, θ, hθ, rfl, _⟩ := hCoords (hcBound hx)
    have hrad : σ * t ∈ Icc (min 0 (σ * r)) (max 0 (σ * r)) := by
      rcases hσ with h | h
      · rw [h, one_mul, min_eq_left hr.le, max_eq_right hr.le]
        simpa only [one_mul] using ht
      · simp only [h, neg_one_mul, min_eq_right (by linarith : -r ≤ 0),
          max_eq_left (by linarith : -r ≤ 0), mem_Icc]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨chart.symm (σ * t, θ), ⟨_, ⟨hrad, hθ⟩, rfl⟩, ?_⟩
    change π (chart.symm (σ * t, θ)) = π (chart.symm (σ * cap t, θ))
    rw [hcapEq ⟨ht.1, ht.2.trans hrw.le⟩]
  let lo := min 0 (σ * r)
  let hi := max 0 (σ * r)
  let cell := Icc lo hi ×ˢ Ico (0 : ℝ) 1
  have hWidth (t : ℝ) (ht : t ∈ Icc lo hi) : |t| < w := by
    have hl : -r ≤ lo := by
      have h := (abs_le.mp (show |σ * r| ≤ r by rw [hσabs, abs_of_pos hr])).1
      exact le_min (by linarith) h
    have hh : hi ≤ r := by
      have h := (abs_le.mp (show |σ * r| ≤ r by rw [hσabs, abs_of_pos hr])).2
      exact max_le hr.le h
    exact (abs_le.mpr ⟨hl.trans ht.1, ht.2.trans hh⟩).trans_lt hrw
  have hCellArea : OrbitSurface.area Γ (π '' (chart.symm '' cell)) =
      ENNReal.ofReal (ell k * Real.sinh r) := by
    have hm : MeasurableSet (chart.symm '' cell) :=
      chart.symm.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_Icc.prod measurableSet_Ico)
    rw [OrbitSurface.area_image Γ hm
      (actual_child_lift_closed_cell_projection_inj Δ F z η.val.1.val η.val.2
        (hs η.val.1.val η.val.1.property) lo hi hWidth)]
    have he := (actualCutLiftFermiChart_symm_measurePreserving Δ η.val.1.val η.val.2).measure_preimage_emb
      chart.symm.measurableEmbedding (chart.symm '' cell)
    rw [preimage_image_eq _ chart.symm.injective] at he
    rw [← he]
    change physicalFermiArea (ell k) (Icc lo hi ×ˢ Ico (0 : ℝ) 1) = _
    rw [physical_closed_radial_cell_area _ _ _ hell (le_trans (min_le_left _ _) (le_max_left _ _))]
    rcases hσ with h | h
    · simp only [h, one_mul, min_eq_left hr.le, max_eq_right hr.le,
        Real.sinh_zero, sub_zero]
    · simp only [h, neg_one_mul, min_eq_right (by linarith : -r ≤ 0),
        max_eq_left (by linarith : -r ≤ 0), Real.sinh_zero, Real.sinh_neg, zero_sub, neg_neg]
  have hSmallArea : μ.real (closure s) ≤ ε := by
    have hμ : μ (closure s) ≤ ENNReal.ofReal (ell k * Real.sinh r) := by
      rw [canonicalArea_apply Γ C hInv hClosed]
      exact (measure_mono hCover).trans_eq hCellArea
    have hp : 0 ≤ ell k * Real.sinh r :=
      mul_nonneg hell.le (Real.sinh_nonneg_iff.mpr hr.le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans
      ((ENNReal.toReal_ofReal hp).trans_le hArea.le)
  have hSub : frontier s ∩ E ⊆
      (fun θ : ℝ => φ (r, θ)) '' stripAngularTrace φ E r := by
    rintro x ⟨hx, hEx⟩
    obtain ⟨θ, hθ, rfl⟩ := hFront x hx
    exact ⟨θ, ⟨hθ, hEx⟩, rfl⟩
  have hBound := (measure_mono (μ := (Measure.hausdorffMeasure 1 : Measure X)) hSub).trans hLen
  rcases hE with rfl | rfl
  · exact ⟨n, r, s, true, rfl, hr, hrw, hRadius, hsOpen, rfl, hCompact, hIntern, hSmallArea, hBound⟩
  · exact ⟨n, r, s, false, rfl, hr, hrw, hRadius, hsOpen, rfl, hCompact, hIntern, hSmallArea, hBound⟩

/-- An arbitrarily thin metric strip about a physical cuff, with its
seam measured relative to an actual regular side of the cut. The
frontier condition at the cuff only asks for the finitely many
endpoints of a cut interface. -/
theorem finiteCut_boundary_thin_strip_choice (k : K) (D : Set X) (hD : IsOpen D)
    (hFinite : (frontier D \ relativeInterior Γ C).Finite) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ (r : ℝ) (s : Set X) (fill : Bool), 0 < r ∧ r < width k ∧ r < R ∧ IsOpen s ∧
      s = {x | infDist x.val (cuff k) < r} ∧
      frontier s ⊆ relativeInterior Γ C ∧ (canonicalArea Γ C).real (closure s) ≤ ε ∧
      (Measure.hausdorffMeasure 1 : Measure X) (if fill then frontier s \ D
        else frontier s ∩ closure D) ≤ ENNReal.ofReal (ell k / 2 + ε) := by
  let w := width k
  have hell : 0 < ell k := finiteCutBoundaryPeriod_pos Δ F hs hd z hz k
  have hw : 0 < w := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (div_pos hell (by norm_num))))
  let τ (n : ℕ) : ℝ := (w / 2) * (1 / ((n : ℝ) + 1))
  have hτ : Tendsto τ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (w / 2))
  have hτpos (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hτlt (n : ℕ) : τ n < w := by
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : τ n ≤ w / 2 := by
      simpa only [τ, mul_one] using mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ w / 2)
    exact hle.trans_lt (by linarith)
  obtain ⟨_, r, s, fill, _, hr, hw, hR', hOpen, hShape, _, h⟩ :=
    finiteCut_boundary_thin_strip_choice_of_radii
      Δ F hs hd z hz k D hD hFinite R ε hR hε τ hτ (fun n => ⟨hτpos n, hτlt n⟩)
  exact ⟨r, s, fill, hr, hw, hR', hOpen, hShape, h⟩

private theorem finiteCut_point_mem_cuff (x : boundary Γ C) : x.val.val ∈ cuff (ConnectedComponents.mk x) := by
    let k := ConnectedComponents.mk x
    have hFrame : range (Axial.conjugateAxis (finiteCutBoundaryFrame Δ F hs hd z hz k)) ⊆
        frontier C := by
      rw [show finiteCutBoundaryFrame Δ F hs hd z hz k =
          liftFrame Δ (i k).val.1.val (i k).val.2 from rfl, ← axisLift_eq_normalized]
      exact (i k).property
    change x.val.val ∈ cuff k
    rw [axisLift_eq_normalized, ← show finiteCutBoundaryFrame Δ F hs hd z hz k =
      liftFrame Δ (i k).val.1.val (i k).val.2 from rfl,
      actual_boundary_projected_axis_eq_trace Γ C (pieceDomain_invariant Δ F z)
        (pieceDomain_closed Δ F z) _ hFrame]
    have hTrace := finiteCutBoundaryTrace_component Δ F hs hd z hz k
    change boundaryLineTrace Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
      (finiteCutBoundaryFrame Δ F hs hd z hz k) = _ at hTrace
    rw [hTrace]
    exact ⟨x, rfl, rfl⟩

private theorem finiteCut_standard_cuffs_disjoint {j k : K} (hjk : j ≠ k) : Disjoint
      {x : OrbitSurface Γ | infDist x (cuff j) < width j}
      {x : OrbitSurface Γ | infDist x (cuff k) < width k} := by
    rw [← actual_child_lift_tube_image Δ F z (i j).val.1.val (i j).val.2 (width j),
      ← actual_child_lift_tube_image Δ F z (i k).val.1.val (i k).val.2 (width k)]
    apply actual_boundary_standard_collar_images_disjoint Δ F hs hd z hz (i j) (i k)
    rwa [boundaryComponentLift_spec, boundaryComponentLift_spec]

/-- The quantitative collar closing can use each cuff's own sequence of good seam radii. -/
theorem finiteCut_collarClosingGeometry_of_radii {D : Set X} (hD : IsOpen D)
    {m : ℕ} (a : Fin m → C(unitInterval, X)) (ha : ∀ j, smoothProperArc Γ C (a j))
    (hFront : ∀ j, range (a j) ⊆ frontier D)
    (hDis : Pairwise (fun j l => Disjoint (range (a j)) (range (a l))))
    (hContacts : ∀ x ∈ frontier D \ relativeInterior Γ C, ∃ j, x = a j 0 ∨ x = a j 1)
    (δ R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hExit : ∀ j, ∃ t : unitInterval, cutClosingCollarWidth δ ≤ dist (a j 0) (a j t) ∧
      cutClosingCollarWidth δ ≤ dist (a j t) (a j 1))
    (τ : K → ℕ → ℝ) (hτ : ∀ k, Tendsto (τ k) atTop (𝓝 0))
    (hτsmall : ∀ k n, 0 < τ k n ∧ τ k n < width k) :
    ∃ Q : CollarClosingGeometry Δ F hs hd z hz D δ ε,
      ∀ k, k ∈ Q.fill ∨ k ∈ Q.empty → ∃ (n : ℕ) (r : ℝ),
        r = τ k n ∧ 0 < r ∧ r < width k ∧ r < R ∧
        Q.strip k = {x | infDist x.val (cuff k) < r} ∧ IsCompact (frontier (Q.strip k)) := by
  classical
  let active := properArcActiveCuffs Γ C a ha
  let error := ε / ((active.card : ℝ) + 1)
  have hError : 0 < error := div_pos hε (by positivity)
  have hQuota : (active.card : ℝ) * error ≤ ε := by
    calc
      _ ≤ ((active.card : ℝ) + 1) * error :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hError.le
      _ = ε := by dsimp [error]; field_simp
  have hFinite : (frontier D \ relativeInterior Γ C).Finite := by
    refine (finite_iUnion (fun j : Fin m => Set.toFinite ({a j 0, a j 1} : Set X))).subset ?_
    intro x hx
    obtain ⟨j, h | h⟩ := hContacts x hx
    · exact mem_iUnion.mpr ⟨j, by simp [h]⟩
    · exact mem_iUnion.mpr ⟨j, by simp [h]⟩
  choose n r S B hChosen hr hWidth hR' hOpen hShape hCompact hInt hArea hLen using fun k : active =>
    finiteCut_boundary_thin_strip_choice_of_radii Δ F hs hd z hz k.val D hD hFinite R error
      hR hError (τ k.val) (hτ k.val) (hτsmall k.val)
  let strip (k : K) : Set X := if hk : k ∈ active then S ⟨k, hk⟩ else ∅
  let filled (k : K) : Bool := if hk : k ∈ active then B ⟨k, hk⟩ else false
  let fill := active.filter fun k => filled k = true
  let empty := active.filter fun k => filled k = false
  have hUsed : fill ∪ empty = active := by
    ext k
    simp only [fill, empty, Finset.mem_union, Finset.mem_filter]
    cases filled k <;> simp
  have hSeparate : Disjoint fill empty := by
    apply Finset.disjoint_left.mpr
    intro k h1 h2
    have ht := (Finset.mem_filter.mp h1).2
    have hf := (Finset.mem_filter.mp h2).2
    exact Bool.noConfusion (ht.symm.trans hf)
  have hStrip (k : K) (hk : k ∈ active) : strip k = S ⟨k, hk⟩ := dite_eq_left hk
  have hFill (k : K) (hk : k ∈ active) : filled k = B ⟨k, hk⟩ := dite_eq_left hk
  have hActive' (k : K) (h : k ∈ fill ∨ k ∈ empty) : k ∈ active :=
    hUsed ▸ Finset.mem_union.mpr h
  have hContactStrip (j : Fin m) (t : Fin 2) :
      let x := if t = 0 then a j 0 else a j 1
      let k := properArcBoundaryComponent Γ C (a j) (ha j) t
      k ∈ active ∧ x ∈ strip k := by
    dsimp only
    let k := properArcBoundaryComponent Γ C (a j) (ha j) t
    have hk : k ∈ active :=
      Finset.mem_image_of_mem (fun p : Fin m × Fin 2 =>
        properArcBoundaryComponent Γ C (a p.1) (ha p.1) p.2) (Finset.mem_univ (j, t))
    refine ⟨hk, ?_⟩
    rw [hStrip k hk, hShape ⟨k, hk⟩]
    have hb : (if t = 0 then a j 0 else a j 1) ∈ boundary Γ C := by
      split_ifs with ht
      · exact ⟨subset_closure (a j 0).property, (ha j).2.1⟩
      · exact ⟨subset_closure (a j 1).property, (ha j).2.2.1⟩
    let x : boundary Γ C := ⟨_, hb⟩
    have hK : ConnectedComponents.mk x = k := by
      unfold k properArcBoundaryComponent
      by_cases ht : t = 0 <;> simp [x, ht]
    have hx := hK ▸ finiteCut_point_mem_cuff Δ F hs hd z hz x
    change infDist x.val.val (cuff k) < r ⟨k, hk⟩
    rw [infDist_zero_of_mem hx]
    exact hr ⟨k, hk⟩
  have hClose k (hk : k ∈ active) :
      closure (strip k) ⊆ {x | infDist x.val (cuff k) < width k} := by
    rw [hStrip k hk, hShape ⟨k, hk⟩]
    have hc : Continuous (fun x : X => infDist x.val (cuff k)) :=
      (continuous_infDist_pt (s := cuff k)).comp continuous_subtype_val
    have hcl := closure_minimal
      (show {x : X | infDist x.val (cuff k) < r ⟨k, hk⟩} ⊆
        {x : X | infDist x.val (cuff k) ≤ r ⟨k, hk⟩} from
          fun x (h : infDist x.val (cuff k) < r ⟨k, hk⟩) =>
            show infDist x.val (cuff k) ≤ r ⟨k, hk⟩ from h.le)
      (isClosed_le hc continuous_const)
    exact fun _ hx => (hcl hx).trans_lt (hWidth ⟨k, hk⟩)
  have hCover : frontier D \ relativeInterior Γ C ⊆
      (⋃ k ∈ fill, strip k) ∪ ⋃ k ∈ empty, strip k := by
    intro x hx
    obtain ⟨j, h | h⟩ := hContacts x hx
    · subst x
      obtain ⟨hk, hx⟩ := hContactStrip j 0
      let k := properArcBoundaryComponent Γ C (a j) (ha j) 0
      have hk' := Finset.mem_union.mp (hUsed.symm ▸ hk)
      have hxt : a j 0 ∈ strip k := by simpa using hx
      exact hk'.elim (fun h => Or.inl (mem_iUnion₂.mpr ⟨k, h, hxt⟩))
        (fun h => Or.inr (mem_iUnion₂.mpr ⟨k, h, hxt⟩))
    · subst x
      obtain ⟨hk, hx⟩ := hContactStrip j 1
      let k := properArcBoundaryComponent Γ C (a j) (ha j) 1
      have hk' := Finset.mem_union.mp (hUsed.symm ▸ hk)
      have hxt : a j 1 ∈ strip k := by
        simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false] using hx
      exact hk'.elim (fun h => Or.inl (mem_iUnion₂.mpr ⟨k, h, hxt⟩))
        (fun h => Or.inr (mem_iUnion₂.mpr ⟨k, h, hxt⟩))
  let Q : CollarClosingGeometry Δ F hs hd z hz D δ ε :=
    { arcCount := m
      arc := a
      proper := ha
      arc_frontier := hFront
      disjoint_arcs := hDis
      arc_exit := hExit
      strip := strip
      fill := fill
      empty := empty
      separate := hSeparate
      used := by intro inst; cases Subsingleton.elim inst (Classical.decEq K); exact hUsed
      open_strip := by
        intro k
        by_cases hk : k ∈ active
        · rw [hStrip k hk]; exact hOpen ⟨k, hk⟩
        · simp [strip, hk]
      disjoint_strips := by
        intro j k hjk
        by_cases hj : j ∈ active
        · by_cases hk : k ∈ active
          · exact (Disjoint.preimage Subtype.val ((finiteCut_standard_cuffs_disjoint Δ F hs hd z hz hjk))).mono
              (hClose j hj) (hClose k hk)
          · simp [strip, hk]
        · simp [strip, hj]
      cover := hCover
      internal_seam := by
        intro k hk
        have hk' := hActive' k hk
        rw [hStrip k hk']; exact hInt ⟨k, hk'⟩
      seamError := fun _ => error
      nonneg_error := fun _ => hError.le
      fill_seam := by
        intro k hk
        have hk' := hActive' k (Or.inl hk)
        have h := hLen ⟨k, hk'⟩
        rw [← hFill k hk', (Finset.mem_filter.mp hk).2] at h
        simpa [hStrip k hk'] using h
      empty_seam := by
        intro k hk
        have hk' := hActive' k (Or.inr hk)
        have h := hLen ⟨k, hk'⟩
        rw [← hFill k hk', (Finset.mem_filter.mp hk).2] at h
        simpa [hStrip k hk'] using h
      sum_error := by
        intro inst
        cases Subsingleton.elim inst (Classical.decEq K)
        simpa only [hUsed, Finset.sum_const, nsmul_eq_mul] using hQuota
      sum_area := by
        intro inst
        cases Subsingleton.elim inst (Classical.decEq K)
        rw [hUsed]
        calc
          _ ≤ ∑ _k ∈ active, error := Finset.sum_le_sum (by
            intro k hk
            rw [hStrip k hk]
            exact hArea ⟨k, hk⟩)
          _ ≤ ε := by simpa only [Finset.sum_const, nsmul_eq_mul] using hQuota }
  refine ⟨Q, ?_⟩
  intro k hk
  have hk' : k ∈ active := hActive' k hk
  refine ⟨n ⟨k, hk'⟩, r ⟨k, hk'⟩, hChosen _, hr _, hWidth _, hR' _, ?_⟩
  rw [show Q.strip k = strip k from rfl, hStrip k hk']
  exact ⟨hShape _, hCompact _⟩

/-- A genuine collar closing once the surviving proper arcs and the
two-distance property from Step 2 have been determined. Each physical
strip can be chosen inside any prescribed radius. -/
theorem finiteCut_collarClosingGeometry {D : Set X} (hD : IsOpen D)
    {m : ℕ} (a : Fin m → C(unitInterval, X)) (ha : ∀ j, smoothProperArc Γ C (a j))
    (hFront : ∀ j, range (a j) ⊆ frontier D)
    (hDis : Pairwise (fun j l => Disjoint (range (a j)) (range (a l))))
    (hContacts : ∀ x ∈ frontier D \ relativeInterior Γ C, ∃ j, x = a j 0 ∨ x = a j 1)
    (δ R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hExit : ∀ j, ∃ t : unitInterval, cutClosingCollarWidth δ ≤ dist (a j 0) (a j t) ∧
      cutClosingCollarWidth δ ≤ dist (a j t) (a j 1)) :
    ∃ Q : CollarClosingGeometry Δ F hs hd z hz D δ ε,
      ∀ k, k ∈ Q.fill ∨ k ∈ Q.empty → ∃ r : ℝ, 0 < r ∧ r < width k ∧ r < R ∧
        Q.strip k = {x | infDist x.val (cuff k) < r} := by
  have hRadius (k : K) :
      ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ ∀ n, 0 < τ n ∧ τ n < width k := by
    have hell : 0 < ell k := finiteCutBoundaryPeriod_pos Δ F hs hd z hz k
    have hw : 0 < width k := Real.arsinh_pos_iff.mpr
      (one_div_pos.mpr (Real.sinh_pos_iff.mpr (div_pos hell (by norm_num))))
    let τ (n : ℕ) : ℝ := (width k / 2) * (1 / ((n : ℝ) + 1))
    refine ⟨τ, ?_, ?_⟩
    · simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (width k / 2))
    · intro n
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : τ n ≤ width k / 2 := by
        simpa only [τ, mul_one] using
          mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ width k / 2)
      exact ⟨by dsimp [τ]; positivity, hle.trans_lt (by linarith)⟩
  choose τ hτ hτsmall using hRadius
  obtain ⟨Q, hQ⟩ := finiteCut_collarClosingGeometry_of_radii Δ F hs hd z hz
    hD a ha hFront hDis hContacts δ R ε hR hε hExit τ hτ hτsmall
  refine ⟨Q, fun k hk => ?_⟩
  obtain ⟨_, r, _, hr, hw, hR', he, _⟩ := hQ k hk
  exact ⟨r, hr, hw, hR', he⟩

/-- If a proper arc does not reach the prescribed distance from both
ends at one point, its endpoints are on a single original cuff and its
whole image lies in that cuff's metric tube. This is the exact
geometric alternative needed before testing boundary-parallelism. -/
theorem finiteCut_properArc_trapped_of_no_exit (a : C(unitInterval, X))
    (ha : smoothProperArc Γ C a)
    (δ : ℝ) (hδ : 0 < δ) (hShort : ∀ k : K, ell k ≤ δ)
    (hNoExit : ¬ ∃ t : unitInterval, cutClosingCollarWidth δ ≤ dist (a 0) (a t) ∧
      cutClosingCollarWidth δ ≤ dist (a t) (a 1)) :
    let k₀ := properArcBoundaryComponent Γ C a ha 0
    let k₁ := properArcBoundaryComponent Γ C a ha 1
    k₀ = k₁ ∧ range a ⊆ {x | infDist x.val (cuff k₀) < cutClosingCollarWidth δ} := by
  intro k₀ k₁
  let w := cutClosingCollarWidth δ
  have hw : 0 < w := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (div_pos hδ (by norm_num))))
  have hWidth k : w ≤ width k := by
    change Real.arsinh (1 / Real.sinh (δ / 2)) ≤ width k
    apply Real.arsinh_le_arsinh.mpr
    apply one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr
      (div_pos (finiteCutBoundaryPeriod_pos Δ F hs hd z hz k) (by norm_num)))
    exact Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right (hShort k) (by norm_num))
  let U (k : K) : Set X := {x | infDist x.val (cuff k) < w}
  have hOpen (k : K) : IsOpen (U k) :=
    isOpen_lt ((continuous_infDist_pt (s := cuff k)).comp continuous_subtype_val) continuous_const
  let b₀ : boundary Γ C := ⟨a 0, ⟨subset_closure (a 0).property, ha.2.1⟩⟩
  let b₁ : boundary Γ C := ⟨a 1, ⟨subset_closure (a 1).property, ha.2.2.1⟩⟩
  have hC₀ : (a 0).val ∈ cuff k₀ := by
    change b₀.val.val ∈ cuff (ConnectedComponents.mk b₀)
    exact finiteCut_point_mem_cuff Δ F hs hd z hz b₀
  have hC₁ : (a 1).val ∈ cuff k₁ := by
    have he : k₁ = ConnectedComponents.mk b₁ := by
      dsimp [k₁, properArcBoundaryComponent, b₁]
    rw [he]
    exact finiteCut_point_mem_cuff Δ F hs hd z hz b₁
  have h₀ : a 0 ∈ U k₀ := by
    change infDist (a 0).val (cuff k₀) < w
    rwa [infDist_zero_of_mem hC₀]
  have h₁ : a 1 ∈ U k₁ := by
    change infDist (a 1).val (cuff k₁) < w
    rwa [infDist_zero_of_mem hC₁]
  have hSub : range a ⊆ U k₀ ∪ U k₁ := by
    rintro _ ⟨t, rfl⟩
    by_contra! hU
    have hD₀ : infDist (a t).val (cuff k₀) ≤ dist (a 0) (a t) := by
      rw [dist_comm]
      exact infDist_le_dist_of_mem hC₀
    have hD₁ : infDist (a t).val (cuff k₁) ≤ dist (a t) (a 1) :=
      infDist_le_dist_of_mem hC₁
    exact hNoExit ⟨t, (le_of_not_gt (fun ht => hU (Or.inl ht))).trans hD₀,
      (le_of_not_gt (fun ht => hU (Or.inr ht))).trans hD₁⟩
  have hK : k₀ = k₁ := by
    by_contra hn
    have hDisj : Disjoint (U k₀) (U k₁) :=
      (Disjoint.preimage Subtype.val (finiteCut_standard_cuffs_disjoint Δ F hs hd z hz hn)).mono
        (fun _ hx => (show _ < w from hx).trans_le (hWidth k₀))
        (fun _ hx => (show _ < w from hx).trans_le (hWidth k₁))
    have hIn := (isPreconnected_range a.continuous).subset_left_of_subset_union
      (hOpen k₀) (hOpen k₁) hDisj hSub ⟨a 0, mem_range_self 0, h₀⟩
    exact disjoint_left.mp hDisj (hIn (mem_range_self 1)) h₁
  exact ⟨hK, (by simpa only [← hK, union_self] using hSub)⟩


open Axial Axial.Classification Axial.CyclicCoordinates FreeLoops
open WP.Geometry.HyperbolicCollar

/-- A path in a physical cuff's metric collar lifts through the actual
cyclic covering, so endpoints on that cuff lie on one lifted waist. -/
theorem finiteCut_cuff_path_lift (k : K) (a : C(unitInterval, X))
    (hNear : ∀ t, infDist (a t).val (cuff k) < width k)
    (h₀ : (a 0).val ∈ cuff k) (h₁ : (a 1).val ∈ cuff k) :
    ∃ p : C(unitInterval, ℍ),
      (∀ t, OrbitSurface.projection Γ (p t) = (a t).val) ∧ range p ⊆ C ∧
      p 0 ∈ axisLift Δ (i k).val.1.val (i k).val.2 ∧
      p 1 ∈ axisLift Δ (i k).val.1.val (i k).val.2 := by
  let u := finiteCutBoundaryRawAxis Δ F hs hd z hz k
  let γ := (deckEquiv Γ).symm u.deck
  have hDeck : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic Γ u γ hDeck
  let Γ' := Subgroup.zpowers (γ : SL(2, ℝ))
  letI : DiscreteTopology Γ' := cyclic_discreteTopology γ hγ
  letI : IsCancelSMul Γ' ℍ := cyclic_isCancelSMul γ hγ
  let π' := OrbitSurface.projection Γ'
  let w := Real.arsinh (1 / Real.sinh (translationLength γ / 2))
  have hPeriod : translationLength γ = ell k :=
    (representedAxis_period_eq Γ u γ hDeck).symm
  have hWidth : w = width k := congrArg (fun u : ℝ => Real.arsinh (1 / Real.sinh (u / 2))) hPeriod
  have hw : 0 < w := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr
      (div_pos (translationLength_pos γ hγ) (by norm_num))))
  let wa := range (hyperbolicAxis γ hγ)
  have hWa : wa = axisLift Δ (i k).val.1.val (i k).val.2 :=
    (representedAxis_range_eq Γ u γ hγ hDeck).symm.trans
      (cutLiftAxis_range Δ (i k).val.1.val (i k).val.2)
  let j (p : cyclicTube γ hγ w) := cyclicInclusion Γ γ p.val
  have hEmbedding : Topology.IsOpenEmbedding j := simple_lift_cyclic_collar_isOpenEmbedding Γ
    (primitiveLoop Γ u)
    (primitiveLoop_simple_of_period_inj Γ u (finiteCutBoundaryRawAxis_injOn Δ F hs hd z hz k))
    (primitiveLift Γ u) (fun _ => rfl) γ (primitiveLift_endpoints Γ u) hγ
  have hRange : range j = {x | infDist x (cuff k) < w} := by
    change range (cyclicInclusion Γ γ ∘ Subtype.val) = _
    rw [range_comp, Subtype.range_val, image_cyclicTube]
    change {x | infDist x (OrbitSurface.projection Γ '' wa) < w} = _
    rw [hWa]
  let eCyc := hEmbedding.isEmbedding.toHomeomorph
  let g (t : unitInterval) : range j := ⟨(a t).val, by rw [hRange, hWidth]; exact hNear t⟩
  have hg : Continuous g := (continuous_subtype_val.comp a.continuous).subtype_mk _
  let b : C(unitInterval, OrbitSurface Γ') :=
    ⟨fun t => (eCyc.symm (g t)).val, continuous_subtype_val.comp (eCyc.symm.continuous.comp hg)⟩
  have hb (t : unitInterval) : cyclicInclusion Γ γ (b t) = (a t).val := by
    change (eCyc (eCyc.symm (g t))).val = (g t).val
    exact congrArg Subtype.val (eCyc.apply_symm_apply (g t))
  obtain ⟨y, hy⟩ := OrbitSurface.projection_surjective Γ' (b 0)
  let cov := OrbitSurface.projection_isCoveringMap Γ'
  let p := cov.liftPath b y hy.symm
  have hp (t : unitInterval) : π' (p t) = b t :=
    congrFun (cov.liftPath_lifts b y hy.symm) t
  have hproj (t : unitInterval) : OrbitSurface.projection Γ (p t) = (a t).val := by
    exact (cyclicInclusion_projection Γ γ (p t)).symm.trans
      ((congrArg (cyclicInclusion Γ γ) (hp t)).trans (hb t))
  have hC : range p ⊆ C := by
    rintro _ ⟨t, rfl⟩
    rw [← preimage_imageDomain Γ C (pieceDomain_invariant Δ F z)]
    change OrbitSurface.projection Γ (p t) ∈ imageDomain Γ C
    rw [hproj t]
    exact (a t).property
  have hEnd (t : unitInterval) (ht : (a t).val ∈ cuff k) : p t ∈ wa := by
    rw [← hWa] at ht
    obtain ⟨x, hx, hxt⟩ := ht
    have hxCyc : π' x ∈ cyclicTube γ hγ w := by
      change infDist (π' x) (π' '' wa) < w
      rw [infDist_zero_of_mem (mem_image_of_mem _ hx)]
      exact hw
    have heq : eCyc.symm (g t) = ⟨π' x, hxCyc⟩ := by
      apply hEmbedding.injective
      exact (hb t).trans hxt.symm
    have hLiftEq : π' (p t) = π' x := (hp t).trans (congrArg Subtype.val heq)
    have hzero : infDist (π' (p t)) (π' '' wa) = 0 := hLiftEq.symm ▸
      infDist_zero_of_mem (mem_image_of_mem _ hx)
    change infDist (π' (p t)) (π' '' range (hyperbolicAxis γ hγ)) = 0 at hzero
    rw [actual_cyclic_distance_Fermi] at hzero
    have hc : IsClosed wa := (isometry_hyperbolicAxis γ hγ).isClosedEmbedding.isClosed_range
    apply (hc.mem_iff_infDist_zero (range_nonempty _)).mpr
    exact (actual_upstairs_distance_Fermi γ hγ (p t)).trans hzero
  exact ⟨p, hproj, hC, hWa ▸ hEnd 0 h₀, hWa ▸ hEnd 1 h₁⟩

/-- A nonexiting proper arc cuts off a compact charged disk along a subarc
of the actual waist. The quotient projection preserves the arc's
Hausdorff length. -/
theorem finiteCut_nonexiting_arc_disk_area_le (a : C(unitInterval, X))
    (ha : smoothProperArc Γ C a)
    (δ : ℝ) (hδ : 0 < δ) (hShort : ∀ k : K, ell k ≤ δ)
    (hNoExit : ¬ ∃ t : unitInterval, cutClosingCollarWidth δ ≤ dist (a 0) (a t) ∧
      cutClosingCollarWidth δ ≤ dist (a t) (a 1))
    (hfinite : (Measure.hausdorffMeasure 1 : Measure X) (range a) ≠ ⊤) :
    let k := properArcBoundaryComponent Γ C a ha 0
    let A := actualCutLiftFrame Δ (i k).val.1.val (i k).val.2
    let base : C := ⟨z, subset_closure (mem_cutComponent Δ F z hz)⟩
    ∃ (disc : Set ℍ) (s t : ℝ), s < t ∧
      IsCompact disc ∧ disc ⊆ C ∧ InjOn (OrbitSurface.projection Γ) disc ∧
      Axial.conjugateAxis A '' Icc s t ⊆ frontier C ∧
      OrbitSurface.projection Γ '' frontier disc =
        (Subtype.val '' range a) ∪ (OrbitSurface.projection Γ '' (Axial.conjugateAxis A '' Icc s t)) ∧
      canonicalArea Γ C (projection Γ C base '' disc) ≤
        2 * (Measure.hausdorffMeasure 1 : Measure X) (range a) ∧ closure (interior disc) = disc := by
  intro k A base
  let k₁ := properArcBoundaryComponent Γ C a ha 1
  let j := i k
  let chart := e k
  let len := ell k
  let π := OrbitSurface.projection Γ
  let ν : Measure (OrbitSurface Γ) := Measure.hausdorffMeasure 1
  have hlen : 0 < len := finiteCutBoundaryPeriod_pos Δ F hs hd z hz k
  have hWidth : cutClosingCollarWidth δ ≤ width k := Real.arsinh_le_arsinh.mpr
    (one_div_le_one_div_of_le
      (Real.sinh_pos_iff.mpr (div_pos hlen (by norm_num)))
      (Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right (hShort k) (by norm_num))))
  obtain ⟨hSame, hTrapped⟩ := finiteCut_properArc_trapped_of_no_exit Δ F hs hd z hz
    a ha δ hδ hShort hNoExit
  let b₀ : boundary Γ C := ⟨a 0, ⟨subset_closure (a 0).property, ha.2.1⟩⟩
  let b₁ : boundary Γ C := ⟨a 1, ⟨subset_closure (a 1).property, ha.2.2.1⟩⟩
  have h₀ : (a 0).val ∈ cuff k := finiteCut_point_mem_cuff Δ F hs hd z hz b₀
  have h₁ : (a 1).val ∈ cuff k := by
    have he : k₁ = ConnectedComponents.mk b₁ := by dsimp [k₁, properArcBoundaryComponent, b₁]
    have hK : k = ConnectedComponents.mk b₁ := hSame.trans he
    rw [hK]
    exact finiteCut_point_mem_cuff Δ F hs hd z hz b₁
  obtain ⟨p, hProj, hDomain, hx₀, hx₁⟩ := finiteCut_cuff_path_lift Δ F hs hd z hz k a
    (fun t => (hTrapped (mem_range_self t) : infDist (a t).val (cuff k) <
      cutClosingCollarWidth δ).trans_le hWidth) h₀ h₁
  have hLiftAxis : range (Axial.conjugateAxis A) = axisLift Δ j.val.1.val j.val.2 :=
    (axisLift_eq_normalized Δ j.val.1.val j.val.2).symm
  have hWaist : range (Axial.conjugateAxis A) ⊆ frontier C := hLiftAxis ▸ j.property
  obtain ⟨s, hs₀⟩ := hLiftAxis.symm ▸ hx₀
  obtain ⟨t, ht₁⟩ := hLiftAxis.symm ▸ hx₁
  let q : Path (Axial.conjugateAxis A s) (Axial.conjugateAxis A t) := ⟨p, hs₀.symm, ht₁.symm⟩
  have hInj : Function.Injective (π ∘ p) := by
    intro u v huv
    apply ha.1
    exact Subtype.ext ((hProj u).symm.trans (huv.trans (hProj v)))
  have hst : s ≠ t := fun h => zero_ne_one (hInj (congrArg π (hs₀.symm.trans (h ▸ ht₁))))
  have hInside (v : unitInterval) (hv : v ∈ Ioo 0 1) : p v ∈ interior C := by
    rw [← preimage_interior Γ C (pieceDomain_invariant Δ F z)]
    change π (p v) ∈ interior (imageDomain Γ C)
    rw [show π (p v) = (a v).val from hProj v]
    exact ha.2.2.2.1 v hv
  have hchart (b : ℝ × ℝ) : chart.symm b = A • fermiPoint b.1 (len * b.2) :=
    actualCutLiftFermiChart_symm_frame Δ j.val.1.val j.val.2 b
  have hWaistCoord (v : ℝ) : chart.symm (0, v / len) = Axial.conjugateAxis A v := by
    rw [hchart, show len * (v / len) = v by field_simp]
    change A • fermiPoint 0 v = A • Axial.axis v
    congr 1
    apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint]
  have hPeriodic (r s : ℝ) : π (A • fermiPoint r (s + len)) = π (A • fermiPoint r s) := by
    let deck : Γ := ⟨cutLiftGenerator Δ j.val.1.val j.val.2,
      cutLiftGenerator_mem_pieceGroup Δ F hs hd z hz j.val.1.val j.val.1.property
        j.val.2 j.property⟩
    have hL : len * (s / len) = s := by field_simp
    have hR : len * (s / len + 1) = s + len := by rw [mul_add, hL, mul_one]
    have h := actualCutLiftFermiChart_symm_add_one Δ j.val.1.val j.val.2 (r, s / len)
    change chart.symm (r, s / len + 1) = (deck : SL(2, ℝ)) • chart.symm (r, s / len) at h
    rw [hchart, hchart, hL, hR] at h
    rw [h]
    exact OrbitSurface.projection_smul Γ deck _
  have hFibers (x y : ℝ) (h : π (Axial.conjugateAxis A x) = π (Axial.conjugateAxis A y)) :
      ∃ n : ℤ, y - x = (n : ℝ) * len := by
    let θ := x / len
    let ψ := y / len
    rw [← hWaistCoord, ← hWaistCoord] at h
    have hNorm (a : ℝ) :
        π (chart.symm (0, Int.fract a)) = π (chart.symm (0, a)) :=
      actual_caller_projection_normalize_angle Δ F hs hd z hz j.val.1.val
        j.val.1.property j.val.2 j.property (0, a)
    have habs : ∀ r ∈ Icc (0 : ℝ) 0, |r| <
        Real.arsinh (1 / Real.sinh (Classes.length Δ j.val.1.val / 2)) := by
      intro r hr
      have hr' : r = 0 := le_antisymm hr.2 hr.1
      rw [hr', abs_zero]
      exact Real.arsinh_pos_iff.mpr
        (one_div_pos.mpr (Real.sinh_pos_iff.mpr (div_pos hlen (by norm_num))))
    have hIn := actual_child_lift_closed_cell_projection_inj Δ F z j.val.1.val j.val.2
      (hs j.val.1.val j.val.1.property) 0 0 habs
    have hEq := hIn
      ⟨(0, Int.fract θ), ⟨⟨le_rfl, le_rfl⟩, Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩
      ⟨(0, Int.fract ψ), ⟨⟨le_rfl, le_rfl⟩, Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩
      ((hNorm θ).trans (h.trans (hNorm ψ).symm))
    have hFract := congrArg Prod.snd (chart.symm.injective hEq)
    refine ⟨Int.floor ψ - Int.floor θ, ?_⟩
    rw [Int.cast_sub]
    have hdiff : ψ - θ = (Int.floor ψ : ℝ) - (Int.floor θ : ℝ) := by
      linarith [Int.fract_add_floor ψ, Int.fract_add_floor θ]
    calc
      y - x = (ψ - θ) * len := by dsimp [ψ, θ]; field_simp
      _ = _ := by rw [hdiff]
  have hRad (x : ℍ) : (fermiCoordinates (A⁻¹ • x)).1 = (chart x).1 := by
    have h := hchart (chart x)
    rw [chart.symm_apply_apply] at h
    nth_rw 1 [h]
    rw [inv_smul_smul, fermiCoordinates_point]
  have hSigned : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x ∈ interior C,
      0 < σ * (fermiCoordinates (A⁻¹ • x)).1 := by
    have hz' := mem_cutComponent Δ F z hz
    have hzR := actual_caller_radial_ne_zero Δ F z j.val.1.val j.val.1.property j.val.2 z hz'
    rcases lt_or_gt_of_ne hzR with hn | hp
    · refine ⟨-1, by norm_num, ?_⟩
      intro x hx
      rw [hRad, neg_one_mul]
      have hle := actual_closed_caller_radial_nonpos Δ F z j.val.1.val j.val.1.property
        j.val.2 z hz' hn x (interior_subset hx)
      have hne := actual_caller_radial_ne_zero Δ F z j.val.1.val j.val.1.property
        j.val.2 x ((pieceDomain_interior_eq_component Δ F z hz) ▸ hx)
      exact neg_pos.mpr (lt_of_le_of_ne hle hne)
    · refine ⟨1, one_ne_zero, ?_⟩
      intro x hx
      rw [hRad, one_mul]
      have hle := actual_closed_caller_radial_nonneg Δ F z j.val.1.val j.val.1.property
        j.val.2 z hz' hp x (interior_subset hx)
      have hne := actual_caller_radial_ne_zero Δ F z j.val.1.val j.val.1.property
        j.val.2 x ((pieceDomain_interior_eq_component Δ F z hz) ▸ hx)
      exact lt_of_le_of_ne hle hne.symm
  obtain ⟨σ, hσ, hSign⟩ := hSigned
  have hImage : π '' range p = Subtype.val '' range a := by
    simp_rw [← range_comp]
    exact congrArg Set.range (funext hProj)
  have hLength : ν (π '' range p) = (Measure.hausdorffMeasure 1 : Measure X) (range a) := by
    rw [hImage]
    have hiso : Isometry (Subtype.val : X → OrbitSurface Γ) := isometry_subtype_coe
    exact hiso.hausdorffMeasure_image (Or.inl (by norm_num)) _
  have hFinish {u v : ℝ} (Q : Path (Axial.conjugateAxis A u) (Axial.conjugateAxis A v))
      (huv : u < v) (hRange : range Q = range p)
      (hQInj : Function.Injective (π ∘ Q))
      (hQInt : ∀ l ∈ Ioo (0 : unitInterval) 1, Q l ∈ interior C) :
      ∃ (disc : Set ℍ) (s t : ℝ), s < t ∧
        IsCompact disc ∧ disc ⊆ C ∧ InjOn π disc ∧
        Axial.conjugateAxis A '' Icc s t ⊆ frontier C ∧
        π '' frontier disc = (Subtype.val '' range a) ∪ (π '' (Axial.conjugateAxis A '' Icc s t)) ∧
        canonicalArea Γ C (projection Γ C base '' disc) ≤
          2 * (Measure.hausdorffMeasure 1 : Measure X) (range a) ∧ closure (interior disc) = disc := by
    have hFinQ : ν (π '' range Q) ≠ ⊤ := by rw [hRange, hLength]; exact hfinite
    obtain ⟨disc, hK, hC, hInj, hFront, hArea, hRegular⟩ :=
      finiteCut_returning_fermi_arc_disk_area_le Δ F z hz base A len hlen hPeriodic hFibers hWaist
        huv Q (hRange.symm ▸ hDomain) hQInt hQInj σ hσ
        (fun l hl => hSign _ (hQInt l hl)) hFinQ
    refine ⟨disc, u, v, huv, hK, hC, hInj, (image_subset_range ..).trans hWaist, ?_, ?_, hRegular⟩
    · rwa [hRange, hImage] at hFront
    · rwa [hRange, hLength] at hArea
  rcases lt_or_gt_of_ne hst with h | h
  · exact hFinish q h rfl hInj hInside
  · apply hFinish q.symm h q.symm_range
    · exact hInj.comp unitInterval.symm_bijective.injective
    · intro l hl
      apply hInside (unitInterval.symm l)
      constructor
      · apply unitInterval.lt_symm_comm.mp
        simpa only [unitInterval.symm_zero] using hl.2
      · apply unitInterval.symm_lt_comm.mp
        simpa only [unitInterval.symm_one] using hl.1

end WP.Spectral.RelativeGeodesic
