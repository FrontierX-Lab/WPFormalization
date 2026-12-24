import Batteries.Tactic.OpenPrivate
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1Cutoff
import Papers.WP.Proof.Local.JointCuspPresmoothing
import Papers.WP.Proof.Geometry.HyperbolicCutoffSmoothing.QuotientRadialEnergy

/-! Uniform cutoff on each intrinsic cusp from the original WP law. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Spectral.CuspAngularNorm
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

open WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
open Metric WP.Geometry.HyperbolicModel.CutoffSmoothing

/-- The existential quantitative estimate of N.1 on the old quotient. This
witness is a compactly supported probability kernel. The conclusion concerns
the clamped output and does not identify the kernel with the heat semigroup. -/
theorem original_N1_radial_quantitative_smoothing
    (α : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 2) (c : ℝ) (hc : 0 < c) :
    ∃ (κ : ℍ → Measure ℍ) (R : ℝ), 0 < R ∧ ∃ (M : NNReal) (C : ℝ), 0 < C ∧
      ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
        (S : Set (OrbitSurface Γ)) (f : OrbitSurface Γ → ℝ) (v : ℝ), 1 < v →
        Measurable f → (∀ q, f q ∈ Icc (0 : ℝ) 1) →
        (∀ q ∈ S, ∀ y ∈ ball q R, f y = 1) →
        MemLp (fun q => (f q : ℂ)) 2 (OrbitSurface.area Γ) →
        weakEnergy Γ (fun q => (f q : ℂ)) ≤ ENNReal.ofReal (c / Real.log v) →
        OrbitSurface.area Γ {q | f q ≠ 0} ≤ ENNReal.ofReal (c * v) →
        let φ := smoothingClamp α ∘ oldQuotientHeatOutput Γ κ f
        LipschitzWith M φ ∧ (∀ q, φ q ∈ Icc (0 : ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
        weakEnergy Γ (fun q => (φ q : ℂ)) ≤ ENNReal.ofReal (C / Real.log v) ∧
        OrbitSurface.area Γ {q | φ q ≠ 0} ≤ ENNReal.ofReal (C * v) := by
  obtain ⟨M, C, hC, hM⟩ := quantitative_radial_cutoff α hα₀ hα c hc
  refine ⟨radialLaw, 3, by norm_num, M, C, hC, ?_⟩
  intro Γ _ _ S f v hv hm hf hpl _ he ha
  exact hM Γ S f v hv hm hf hpl he ha

set_option maxHeartbeats 5200000 in
-- The intrinsic angular event and measured sphere source are reduced simultaneously.
open _root_.Classical in
/-- The intrinsic original fixed cusp estimate, with the area and incidence
bounds obtained from the same triangular mesh used in the interpolation.
Only triangulation and finite planar resistance comparison are supplied. -/
theorem joint_cusp_failure_probability_radial
    (hBow : BowditchClosedSurfaceTriangulation)
    (hResistance : PlanarResistanceCountComparison) :
    ∃ (M : NNReal) (u₀ E Q C₀ : ℝ), 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₀ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N + 2)) (j : Fin (N + 2)) (u : ℝ), u₀ ≤ u →
    let μ := wpProbability (G₀) 0 (N + 2)
    let bad := {X : (G₀).Moduli 0 (N + 2) (fun _ => 0) |
      let C := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
        (ENNReal.ofReal (Q * u)) (ENNReal.ofReal (E / Real.log u))}
    NullMeasurableSet bad μ ∧
    ∃ B : Set ((G₀).Moduli 0 (N + 2) (fun _ => 0)), MeasurableSet B ∧ bad ⊆ B ∧
      μ bad = μ B ∧ μ B ≤ ENNReal.ofReal (C₀ * resistanceFailureRate u) := by
  let α : ℝ := 1 / 8
  have hα₀ : 0 < α := by norm_num [α]
  have hα : α < 1 / 2 := by norm_num [α]
  let R : ℝ := 3
  have hR : 0 < R := by norm_num [R]
  obtain ⟨A, L, D, P, dv, dc, _, _, _, hP, htri⟩ :=
    filled_presmoothing_from_mesh actual_normal_minimizing_segment_comparison
      actual_squared_distance_hessian_comparison hBow R hR.le
  obtain ⟨c, hc, hcount⟩ := hResistance (2 * dv)
  obtain ⟨u₀, E, Q, hu₀, hE, _, hgood⟩ := htri c hc
  obtain ⟨C₀, hC, hmean⟩ := original_wp_bad_cusp_mean_bound W₀ T₀ μ₀ J₀ dc P c hP hc
  let J := max E Q
  have hJE : E ≤ J := le_max_left _ _
  have hJQ : Q ≤ J := le_max_right _ _
  obtain ⟨M, C₁, hC₁, hsmooth⟩ := quantitative_radial_cutoff α hα₀ hα J (hE.trans_le hJE)
  refine ⟨M, u₀, C₁, C₁, C₀, hu₀, hC₁, hC₁.le, hC, ?_⟩
  intro N hN hs j u hu μ bad
  let a := ENNReal.ofReal (C₁ * u)
  let b := ENNReal.ofReal (C₁ / Real.log u)
  obtain ⟨hm, he, B, hB, hsub, hmass⟩ := joint_cusp_failure_eq_uniform N hs j M a b
  refine ⟨hm, B, hB, hsub, hmass.symm, (hmass.trans he).le.trans ?_⟩
  let Ω := (G₀).Moduli 0 (N + 2) (fun _ => 0)
  let C (X : Ω) := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
  let _ (X : Ω) := (C X).discrete
  let _ (X : Ω) := (C X).free
  let root (X : Ω) : FilledPoint (C X).lift.group :=
    oldPoint (C X).lift.group (OrbitSurface.projection (C X).lift.group UpperHalfPlane.I)
  let S (X : Ω) := sourcePointed (C X) (root X)
  let mesh (X : Ω) : ClosedSurfaceTriangulation (S X) A L D :=
    (hgood _ _ (C X) (root X)).choose
  have hspec (X : Ω) := (hgood _ _ (C X) (root X)).choose_spec
  let V (X : Ω) := (mesh X).Vertex
  let _ (X : Ω) : Fintype (V X) := (mesh X).vertexFinite
  let graph (X : Ω) := triangleOneSkeleton (mesh X).vertices
  let assign (X : Ω) : Fin (N + 2) → V X := (hspec X).2.2.choose
  let fail (X : Ω) (i : Fin (N + 2)) := ¬HasOriginalCuspCutoff (C X).lift.group
    ((C X).atlas.generator ((C X).labels i)) M a b
  refine hmean (N + 2) (by omega) hs u (hu₀.le.trans hu) V graph assign fail
    (fun X => (hspec X).1) ?_ (fun X => (hspec X).2.2.choose_spec.1) ?_
  · intro X
    have hS : Nonempty (S X ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
      wp_filled_sphere WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping
        W₀ (N + 2) hs X
    exact hcount (V X) (graph X) (spherical_triangulation_planar (S X) A L D (mesh X) hS)
      (hspec X).2.1 u (hu₀.le.trans hu)
  intro X i hbad
  by_contra hnot
  have hex : ∃ B : Finset (V X), (B.card : ℝ) ≤ c⁻¹ * u ∧
      ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance (graph X) (assign X i) B := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨B', hcard, hres⟩ := hex
  obtain ⟨f, hf, hrange, hplateau, _, henergy, harea⟩ :=
    (hspec X).2.2.choose_spec.2 i u hu B' hcard hres
  let U := closure (cuspRegion (C X).lift.group normInnerCut
    ((C X).atlas.generator ((C X).labels i)))
  have hball (q : OrbitSurface (C X).lift.group) (hq : q ∈ U)
      (y : OrbitSurface (C X).lift.group) (hy : y ∈ ball q R) : f y = 1 :=
    hplateau y ((infDist_le_dist_of_mem hq).trans (mem_ball.mp hy).le)
  have h1 : 1 < u := hu₀.trans_le hu
  have h2 := henergy.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hJE (Real.log_pos h1).le))
  have h3 := harea.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hJQ (zero_le_one.trans h1.le)))
  obtain ⟨hlip, hφ, hone, hen, haf⟩ :=
    hsmooth (C X).lift.group U f u h1 hf.measurable hrange hball h2 h3
  exact hbad ⟨_, hlip, hφ, hone, haf, hen⟩

open private cutoff_scale_for_error from
  Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1Cutoff

set_option maxHeartbeats 3500000 in
-- The physical model retains the original measured WP presentation on all labels.
open _root_.Classical in
/-- Both uniform conclusions of Appendix N.1, without a heat kernel, a permutation
hypothesis or a choice of exceptional sets depending on a sampled root. -/
theorem joint_cusp_original_radial_cutoff
    (hBow : BowditchClosedSurfaceTriangulation)
    (hResistance : PlanarResistanceCountComparison) :
    ∃ (M : NNReal) (u₀ C₀ : ℝ), 1 < u₀ ∧ 0 < C₀ ∧
      (∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)) (u : ℝ), u₀ ≤ u →
      ∃ B : Set ((G₀).Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability (G₀) 0 (N+2) B ≤ ENNReal.ofReal (C₀*resistanceFailureRate u) ∧
        ∀ X ∉ B,
          let C := ((W₀).typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspH1Cutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal (C₀*u)) (ENNReal.ofReal (C₀ / Real.log u))) ∧
      ∀ ε p : ℝ, 0 < ε → 0 < p → ∃ a : ℝ, 0 < a ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)),
      ∃ B : Set ((G₀).Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability (G₀) 0 (N+2) B ≤ ENNReal.ofReal p ∧
        ∀ X ∉ B,
          let C := ((W₀).typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspH1Cutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal a) (ENNReal.ofReal ε) := by
  obtain ⟨M, u₀, E, Q, D, hu₀, hE, _, _, hprob⟩ :=
    joint_cusp_failure_probability_radial hBow hResistance
  let C₀ := max E (max Q D)
  have hE₀ : E ≤ C₀ := le_max_left _ _
  have hQ₀ : Q ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hD₀ : D ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C₀ := hE.trans_le hE₀
  have hRate : ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N+2)) (j : Fin (N+2)) (u : ℝ), u₀ ≤ u →
      ∃ B : Set ((G₀).Moduli 0 (N+2) (fun _ => 0)), MeasurableSet B ∧
        wpProbability (G₀) 0 (N+2) B ≤ ENNReal.ofReal (C₀*resistanceFailureRate u) ∧
        ∀ X ∉ B,
          let C := ((W₀).typeData 0 (N+2) hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          HasOriginalCuspH1Cutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal (C₀*u)) (ENNReal.ofReal (C₀ / Real.log u)) := by
    intro N hN hs j u hu
    obtain ⟨_, B, hb, hsB, _, hmass⟩ := hprob N hN hs j u hu
    have hv := hu₀.trans_le hu
    have hlog := Real.log_nonneg hv.le
    have hr : 0 ≤ resistanceFailureRate u :=
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hv.le) _) hlog
    refine ⟨B, hb, hmass.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hD₀ hr)), ?_⟩
    intro X hX
    let C := ((W₀).typeData 0 (N+2) hs).sourceCusps X
    let := C.discrete
    let := C.free
    let : IsFiniteMeasure (OrbitSurface.area C.lift.group) := ⟨lt_top_iff_ne_top.mpr
      ((source_lift_total_area W₀ hs X).trans_ne ENNReal.ofReal_ne_top)⟩
    have hCut : HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
        (ENNReal.ofReal (Q * u)) (ENNReal.ofReal (E / Real.log u)) :=
      of_not_not fun h => hX (hsB h)
    obtain ⟨φ, hlip, hφ, hone, ha, he⟩ := hCut
    apply original_cusp_cutoff_weak_h1 _ _ _ _ _ ENNReal.ofReal_ne_top
    exact ⟨φ, hlip, hφ, hone,
      ha.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hQ₀ (zero_le_one.trans hv.le))),
      he.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE₀ hlog))⟩
  refine ⟨M, u₀, C₀, hu₀, hC, hRate, ?_⟩
  intro ε p hε hp
  obtain ⟨u, hu, huE, huP⟩ := cutoff_scale_for_error (C := C₀) hu₀ hε hp
  refine ⟨C₀ * u, mul_pos hC (zero_lt_one.trans (hu₀.trans_le hu)), ?_⟩
  intro N hN hs j
  obtain ⟨B, hB, hPr, hgood⟩ := hRate N hN hs j u hu
  refine ⟨B, hB, hPr.trans (ENNReal.ofReal_le_ofReal huP), ?_⟩
  intro X hX
  obtain ⟨φ, hL, hφ, ho, ha, hl, gx, gy, hg, he⟩ := hgood X hX
  exact ⟨φ, hL, hφ, ho, ha, hl, gx, gy, hg, he.trans (ENNReal.ofReal_le_ofReal huE)⟩

end WP.V5.CuspOpening
