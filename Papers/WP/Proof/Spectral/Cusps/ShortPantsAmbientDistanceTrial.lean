import Papers.WP.Proof.Spectral.Cusps.ActualOriginalShortPantsMass
import Papers.WP.Proof.Spectral.Cusps.ShortPantsSaturatedTrial
import Papers.WP.Proof.Spectral.Cheeger.DenseSignedCutDistance
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualClosedCutArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootFibreArea

/-! The original ambient short-pants distance trial. Its physical cutoff
energy is supported on the actual waist tube, and the original entire
pants area provides its Rayleigh mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set Metric MeasureTheory Filter Function
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.V5.CuspOpening WP.Spectral.DenseCheeger
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "U" => ambientComponentImage Δ F z

/-- The closed original pants are not needed as a new carrier for the
Dirichlet trial. The trial lives on the original complete surface and
vanishes outside the actual open cut piece. Its Rayleigh bound is 6s. -/
theorem exists_actual_ambient_short_pants_distance_trial
    (hχ : finiteCutBettiEuler Δ hf F hs hd z hz = -1) (c : Classes.Primitive Δ)
    (hFront : frontier U = Classes.trace Δ c) (hShort : Classes.length Δ c ≤ 1 / 48) :
    ∃ f : OrbitSurface Δ → ℝ, LipschitzWith 1 f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, f x = min 1 (infDist x Uᶜ)) ∧ (∀ x ∉ U, f x = 0) ∧
      5 ≤ (∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂OrbitSurface.area Δ) ∧
      weakEnergy Δ (fun p => (f p : ℂ)) ≤ ENNReal.ofReal (6 * Classes.length Δ c) *
        ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂OrbitSurface.area Δ := by
  let f (x : OrbitSurface Δ) := min 1 (infDist x Uᶜ)
  let μ := OrbitSurface.area Δ
  let s := Classes.length Δ c
  let k := 2 * s * Real.sinh 1
  let T : Set (OrbitSurface Δ) := {x | infDist x (Classes.trace Δ c) ≤ 1}
  let m := ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂μ
  let w := weakEnergy Δ (fun p => (f p : ℂ))
  have hLip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      (abs_min_sub_min_le_max (1:ℝ) (infDist p Uᶜ) 1 (infDist q Uᶜ)).trans
        (max_le (by simp) (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
          (lipschitz_infDist_pt (s := Uᶜ)).dist_le_mul p q))
  have hRange (x : OrbitSurface Δ) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨le_min zero_le_one infDist_nonneg,min_le_left ..⟩
  have hZero (x : OrbitSurface Δ) (hx : x ∉ U) : f x = 0 := by
    dsimp only [f]
    rw [infDist_zero_of_mem hx, min_eq_right zero_le_one]
  have hU : IsOpen U := ambientComponentImage_open Δ F z
  have hUn : (U).Nonempty := ⟨_, z, mem_cutComponent Δ F z hz, rfl⟩
  have hT : IsClosed T := isClosed_le (continuous_infDist_pt _) continuous_const
  have hFrontT : frontier U ⊆ T := by
    intro x hx
    change infDist x (Classes.trace Δ c) ≤ 1
    rw [infDist_zero_of_mem (hFront ▸ hx)]
    norm_num
  have hUCn : (Uᶜ).Nonempty := by
    have hex : (frontier U).Nonempty := by
      rw [hFront]
      exact ⟨_, _, mem_range_self (0:ℝ), rfl⟩
    obtain ⟨p,hp⟩ := hex
    rw [hU.frontier_eq] at hp
    exact ⟨p,hp.2⟩
  have hOne (x : OrbitSurface Δ) (hx : x ∈ U) (ht : x ∉ T) : f x = 1 := by
    have hc := infDist_frontier_le_abs_signedCutDistance (orbitSurface_ball_isPreconnected Δ)
      hU hUn hUCn x
    rw [hFront,signedCutDistance,infDist_zero_of_mem hx,sub_zero,abs_of_nonneg infDist_nonneg] at hc
    have ht₀ : 1 < infDist x (Classes.trace Δ c) := lt_of_not_ge ht
    exact min_eq_left (ht₀.le.trans hc)
  have hFlat (x : ℍ) (hx : OrbitSurface.projection Δ x ∉ T) :
      originalRealLift Δ f =ᶠ[𝓝 (x.re,x.im)] fun _ => f (OrbitSurface.projection Δ x) := by
    let X := OrbitSurface.projection Δ x
    have hLocal : ∃ V : Set (OrbitSurface Δ), IsOpen V ∧ X ∈ V ∧
        (∀ p ∈ V, f p = f X) := by
      by_cases hin : X ∈ U
      · refine ⟨U ∩ Tᶜ,hU.inter hT.isOpen_compl,⟨hin,hx⟩,?_⟩
        intro y hy
        rw [hOne y hy.1 hy.2,hOne X hin hx]
      · have h := show X ∈ (frontier U)ᶜ from fun h => hx (hFrontT h)
        rw [compl_frontier_eq_union_interior,hU.interior_eq] at h
        refine ⟨interior Uᶜ,isOpen_interior,h.resolve_left hin,?_⟩
        intro y hy
        rw [hZero y (interior_subset hy),hZero X hin]
    obtain ⟨V,hV,hXV,hConst⟩ := hLocal
    let q := actualPlaneProjection Δ
    let p : Plane := (x.re,x.im)
    have hUp : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
    have hp : p ∈ upperPlane := x.im_pos
    have hN : upperPlane ∈ 𝓝 p := hUp.mem_nhds hp
    have hPr : q p = X := actualPlaneProjection_upstairs Δ x
    have hqc : ContinuousAt q p := (continuousOn_actualPlaneProjection Δ p hp).continuousAt hN
    have hNv : q ⁻¹' V ∈ 𝓝 p := hqc.preimage_mem_nhds (hV.mem_nhds (hPr.symm ▸ hXV))
    filter_upwards [hN,hNv] with y hy hyV
    let g : ℍ := ⟨⟨y.1,y.2⟩,hy⟩
    change originalRealLift Δ f (g.re,g.im) = f X
    rw [old_opening_plane_lift_projection, ← actualPlaneProjection_upstairs Δ]
    exact hConst _ hyV
  have hUArea : μ U = ENNReal.ofReal (2 * Real.pi) := by
    have hMP := actual_closed_cut_measurePreserving Δ F z hz
    have h := congrArg (fun μ => μ univ) hMP.map_eq
    rw [Measure.map_apply hMP.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h
    have hk := finiteCut_area_betti_euler Δ hf F hs hd z hz
    rw [hχ] at hk
    change canonicalArea (pieceGroup Δ F z) (pieceDomain Δ F z) univ = _ at hk
    rw [← h]
    convert hk using 1
    norm_num
  have hTArea : μ T ≤ ENNReal.ofReal k := actual_primitive_root_fibre_area_le Δ c 1
  have hTF : μ T ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono (subset_univ _))
  have hDiffF : μ (U \ T) ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono (subset_univ _))
  have hs0 : 0 < s := Classes.length_pos Δ c
  have hk0 : 0 ≤ k := by positivity
  have hTcap : (μ T).toReal ≤ k := by
    simpa only [ENNReal.toReal_ofReal hk0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hTArea
  have hSurv : 2 * Real.pi - k ≤ (μ (U \ T)).toReal := by
    have hSub : U ⊆ (U \ T) ∪ T := by
      intro x hx
      by_cases ht : x ∈ T
      · exact Or.inr ht
      · exact Or.inl ⟨hx,ht⟩
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hDiffF,hTF⟩)
      ((measure_mono hSub).trans (measure_union_le (U \ T) T))
    rw [hUArea,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_add hDiffF hTF] at h
    linarith
  have hmass : μ (U \ T) ≤ m := by
    have h1 : ∀ᵐ x ∂μ.restrict (U \ T), ENNReal.ofReal (f x ^ 2) = 1 := by
      filter_upwards [ae_restrict_mem (hU.measurableSet.diff hT.measurableSet)] with x hx
      rw [hOne x hx.1 hx.2]
      norm_num
    have hId : μ (U \ T) = ∫⁻ x in U \ T, ENNReal.ofReal (f x ^ 2) ∂μ := by
      rw [lintegral_congr_ae h1,lintegral_const,one_mul,Measure.restrict_apply_univ]
    rw [hId]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hmF : m ≠ ⊤ := by
    apply ne_top_of_le_ne_top hf
    calc
      m ≤ ∫⁻ _ : OrbitSurface Δ, (1:ℝ≥0∞) ∂μ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (f x ^ 2) ≤ 1
        exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (hRange x).1 (hRange x).2)
      _ = _ := by rw [lintegral_const,one_mul]
  have hmR := hSurv.trans (ENNReal.toReal_mono hmF hmass)
  have hW : w ≤ 10 * ENNReal.ofReal k :=
    (actual_one_lipschitz_cutoff_weakEnergy_le_ten Δ hLip T hT.measurableSet hFlat).trans
      (mul_le_mul' le_rfl hTArea)
  have hwF : w ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hW
  have hwR : w.toReal ≤ 10*k := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hW
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal hk0] using h
  have hSinh : Real.sinh 1 < 3/2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_one_lt_three,Real.exp_pos (-1)]
  have hk : k ≤ 3*s := by
    dsimp [k]
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hSinh.le)]
  have hm5 : 5 ≤ m.toReal := by linarith [show s ≤ 1/48 from hShort,Real.pi_gt_three]
  have hRay : w.toReal ≤ (6*s)*m.toReal := calc
    _ ≤ 10*k := hwR
    _ ≤ 10*(3*s) := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ = (6*s)*5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm5 (by positivity)
  have hm5' := ENNReal.ofReal_le_ofReal hm5
  rw [ENNReal.ofReal_toReal hmF,ENNReal.ofReal_ofNat] at hm5'
  have hRay' := ENNReal.ofReal_le_ofReal hRay
  rw [ENNReal.ofReal_toReal hwF, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hmF] at hRay'
  exact ⟨f,hLip,hRange,fun _ => rfl,hZero,hm5',hRay'⟩

end WP.V5.Spectral.ShortPantsResidual
