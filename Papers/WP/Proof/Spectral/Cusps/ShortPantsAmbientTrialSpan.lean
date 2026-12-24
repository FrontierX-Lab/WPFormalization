import Papers.WP.Proof.Spectral.Cusps.ShortPantsAmbientDistanceTrial
import Papers.WP.Proof.Spectral.FixedEnergy.DisjointTrialCount
import Papers.WP.Proof.Geometry.ActualWeakGradient.SeparatedTrialEnergy
import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler

/-! Finite sums of genuine ambient short-pants cutoffs. Adjacent pants
may share waist curves, which have zero area in the same quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory Filter Finset
open scoped UpperHalfPlane MatrixGroups ENNReal Topology InnerProductSpace

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.FermiCollar.ApprovedClassical WP.V5.Stage1.FixedEnergy
open WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.CuspOpening WP.V5.Spectral.FilledL2Transfer WP.V5.DenseSpectral
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "μ" => OrbitSurface.area Γ
local notation "H" => ActualPDE.L2Space Γ

private theorem inner_toLp_eq_zero_of_disjoint_regions {u v : OrbitSurface Γ → ℂ}
    {U V : Set (OrbitSurface Γ)} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hU : ∀ x ∉ U, u x = 0) (hV : ∀ x ∉ V, v x = 0) (h : Disjoint U V) :
    inner ℂ (hu.toLp u) (hv.toLp v) = 0 := by
  rw [L2.inner_def]
  have he : (fun x => inner ℂ ((hu.toLp u) x) ((hv.toLp v) x)) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx
    rw [hux,hvx]
    by_cases hx : x ∈ U
    · rw [hV x (fun h' => Set.disjoint_left.mp h hx h'),inner_zero_right]
    · rw [hU x hx,inner_zero_left]
  rw [integral_congr_ae he,integral_zero]

/-- The original disjoint open pants regions furnish a trial space on the
complete surface. Intersecting with the constant-perpendicular space
costs at most one dimension. -/
theorem exists_actual_short_pants_ambient_trial_spaces [IsFiniteMeasure μ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {k : ℕ} (U : Fin k → Set (OrbitSurface Γ)) (c : Fin k → Classes.Primitive Γ)
    (hU : ∀ i, IsOpen (U i)) (hFront : ∀ i, frontier (U i) = Classes.trace Γ (c i))
    (hD : Pairwise fun i j => Disjoint (U i) (U j))
    (t : ℝ) (ht : 0 ≤ t) (u : Fin k → OrbitSurface Γ → ℝ)
    (hLip : ∀ i, LipschitzWith 1 (u i)) (hBd : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1)
    (hZero : ∀ i x, x ∉ U i → u i x = 0)
    (hN : ∀ i, 5 ≤ ∫⁻ x, ENNReal.ofReal (u i x ^ 2) ∂μ)
    (hE : ∀ i, weakEnergy Γ (fun x => (u i x : ℂ)) ≤ ENNReal.ofReal t *
      ∫⁻ x, ENNReal.ofReal (u i x ^ 2) ∂μ) :
    ∃ (hf : ∀ i, MemLp (fun p => (u i p : ℂ)) 2 μ) (W V : Submodule ℂ H),
      W = LinearMap.range
        (Fintype.linearCombination ℂ (fun i => (hf i).toLp (fun p => (u i p : ℂ)))) ∧
      FiniteDimensional ℂ W ∧ Module.finrank ℂ W = k ∧
      FiniteDimensional ℂ V ∧ k - 1 ≤ Module.finrank ℂ V ∧ V ≤ W ∧
      V ≤ (ActualOperator.laplacian Γ hG).kerᗮ ∧
      ∀ x ∈ W, ActualDualEnergy.energy Γ hG x ≤ ENNReal.ofReal (t * ‖x‖ ^ 2) ∧
        ∀ᵐ p ∂μ, p ∉ ⋃ i, U i → (x : H) p = 0 := by
  classical
  let f (i : Fin k) (p : OrbitSurface Γ) : ℂ := u i p
  have hZ (i : Fin k) (p : OrbitSurface Γ) (hp : p ∉ U i) : f i p = 0 := by
    simp only [f,hZero i p hp,Complex.ofReal_zero]
  have hCont (i : Fin k) : Continuous (f i) :=
    Complex.continuous_ofReal.comp (hLip i).continuous
  have hMem (i : Fin k) : MemLp (f i) 2 μ := by
    apply MemLp.of_bound (hCont i).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      change ‖(u i p : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hBd i p).1]
      exact (hBd i p).2
  let g (i : Fin k) := (hMem i).toLp (f i)
  have hMass (i : Fin k) : (∫⁻ p, ENNReal.ofReal (u i p ^ 2) ∂μ) =
      ENNReal.ofReal (‖g i‖ ^ 2) := by
    have h := raw_mass_eq_ofReal_toLp_norm_sq μ (f i) (hMem i)
    convert h using 2
    funext p
    change ENNReal.ofReal (u i p ^ 2) = ENNReal.ofReal (‖(u i p : ℂ)‖ ^ 2)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hBd i p).1]
  have hPos (i : Fin k) : g i ≠ 0 := by
    intro he
    have h := hN i
    rw [hMass,he,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),ENNReal.ofReal_zero] at h
    norm_num at h
  have hGram (i j : Fin k) (hne : i ≠ j) : inner ℂ (g i) (g j) = 0 :=
    inner_toLp_eq_zero_of_disjoint_regions Γ (hMem i) (hMem j) (hZ i) (hZ j) (hD hne)
  let T := Fintype.linearCombination ℂ g
  have hnorm (a : Fin k → ℂ) :
      ‖T a‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 * ‖g i‖ ^ 2 := by
    have h := diagonal_inner_sum g g a hGram
    have hs (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    calc
      _ = (inner ℂ (T a) (T a)).re := (hs _).symm
      _ = ∑ i, ‖a i‖ ^ 2 * (inner ℂ (g i) (g i)).re := by
        rw [show T a = ∑ i, a i • g i from Fintype.linearCombination_apply ℂ g a]
        exact h
      _ = _ := sum_congr rfl (fun i _ => congrArg (fun q : ℝ => ‖a i‖ ^ 2 * q) (hs _))
  have hInj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have hsum := hnorm a
    rw [ha,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsum
    funext i
    have hi : ‖a i‖ ^ 2 * ‖g i‖ ^ 2 ≤ ∑ j : Fin k, ‖a j‖ ^ 2 * ‖g j‖ ^ 2 :=
      single_le_sum (f := fun j => ‖a j‖ ^ 2 * ‖g j‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i)
    rw [← hsum] at hi
    have hn := nonpos_of_mul_nonpos_left hi (pow_pos (norm_pos_iff.mpr (hPos i)) _)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a i)])
  let phi : Module.Dual ℂ (Fin k → ℂ) := (innerₛₗ ℂ (ActualOperator.oneL2 Γ)).comp T
  let J := T.comp (LinearMap.ker phi).subtype
  have hJ : Function.Injective J := fun x y hxy => Subtype.ext (hInj hxy)
  let V := LinearMap.range J
  have hPerp : V ≤ (ActualOperator.laplacian Γ hG).kerᗮ := by
    have hzero := ActualOperator.zero_eigenspace_eq_constants Γ hG
    have hker : eigenspace (ActualOperator.laplacian Γ hG) 0 =
        (ActualOperator.laplacian Γ hG).ker := by simp [eigenspace,LinearPMap.ker]
    rw [← hker,hzero]
    rintro x ⟨a,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr a.property
  have hdim : k - 1 ≤ Module.finrank ℂ V := by
    rw [LinearMap.finrank_range_of_inj hJ]
    have h := LinearMap.finrank_range_add_finrank_ker phi
    have hle := Submodule.finrank_mono (le_top : LinearMap.range phi ≤ ⊤)
    simp only [finrank_top,Module.finrank_self] at hle
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    omega
  let gx (i : Fin k) : Plane → ℂ := fun z => (lineDeriv ℝ (originalRealLift Γ (u i)) z (1,0) : ℝ)
  let gy (i : Fin k) : Plane → ℂ := fun z => (lineDeriv ℝ (originalRealLift Γ (u i)) z (0,1) : ℝ)
  have hg (i : Fin k) : IsWeakGradient Γ (f i) (gx i) (gy i) :=
    old_opening_plane_lift_weak_gradient Γ (hLip i)
  let S (i : Fin k) := OrbitSurface.projection Γ ⁻¹' U i
  let μD := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
  have hloc : ∀ᵐ z ∂μD, ∀ i, z ∉ S i → gx i (z.re,z.im) = 0 ∧ gy i (z.re,z.im) = 0 := by
    apply ae_all_iff.mpr
    intro i
    have hTr : cutTrace Γ {c i} = frontier (U i) := by
      rw [hFront]
      ext p
      simp [cutTrace]
    have hnull : μ (frontier (U i)) = 0 :=
      hTr ▸ MarkedCut.cutTrace_area_zero Γ ({c i} : Finset (Classes.Primitive Γ))
    let P := OrbitSurface.projection Γ ⁻¹' frontier (U i)
    have hP : MeasurableSet P :=
      OrbitSurface.measurable_projection Γ isClosed_frontier.measurableSet
    have hpn : μD P = 0 := by
      rw [OrbitSurface.area_apply Γ isClosed_frontier.measurableSet] at hnull
      simpa only [μD,Measure.restrict_apply hP] using hnull
    have hs : tsupport (f i) ⊆ closure (U i) :=
      closure_mono (fun p hp => by
        by_contra hn
        exact hp (hZ i p hn))
    filter_upwards [ae_restrict_of_ae (actual_weak_gradient_zero_off_support Γ (hg i)),
      measure_eq_zero_iff_ae_notMem.mp hpn] with z hz hp hzU
    apply hz
    intro hs'
    apply hp
    change OrbitSurface.projection Γ z ∈ closure (U i) \ interior (U i)
    rw [(hU i).interior_eq]
    exact ⟨hs hs',hzU⟩
  let W := LinearMap.range T
  have hRank : Module.finrank ℂ W = k := by
    rw [LinearMap.finrank_range_of_inj hInj,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hInc : V ≤ W := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  refine ⟨hMem, W, V, rfl, LinearMap.finiteDimensional_range T, hRank,
    LinearMap.finiteDimensional_range J, hdim, hInc, hPerp, ?_⟩
  rintro x ⟨a,rfl⟩
  let w (p : OrbitSurface Γ) := ∑ i, a i * f i p
  have hw : MemLp w 2 μ := by
    exact memLp_finsetSum Finset.univ (f := fun i => fun p => a i * f i p)
      (fun i _ => (hMem i).const_smul (a i))
  have hRep : hw.toLp w = T a := by
    rw [show T a = ∑ i, a i • g i from Fintype.linearCombination_apply ℂ g _]
    apply Lp.ext
    filter_upwards [hw.coeFn_toLp, Lp.coeFn_finsetSum Finset.univ (fun i => a i • g i),
      ae_all_iff.mpr (fun i => (Lp.coeFn_smul (a i) (g i)).trans
        ((hMem i).coeFn_toLp.fun_comp (fun z => a i * z)))] with p hw' hsum hterm
    rw [hw',hsum]
    change (∑ i, a i * f i p) = _
    simp only [Finset.sum_apply]
    exact sum_congr rfl (fun i _ => by simpa only [Function.comp_apply] using (hterm i).symm)
  constructor
  · change ActualDualEnergy.energy Γ hG (T a) ≤ ENNReal.ofReal (t * ‖T a‖ ^ 2)
    rw [← hRep,actual_form_dictionary Γ hG w hw,hRep,hnorm]
    have hsum : weakEnergy Γ w ≤ ∑ i, ENNReal.ofReal (‖a i‖ ^ 2) *
          weakEnergy Γ (f i) := by
      simpa only [w,sub_zero,weakEnergy_eq_gradientEnergy Γ (hg _)] using
        (actual_weak_energy_centered_sum_of_disjoint_gradients Γ f gx gy hg S
          (fun i => OrbitSurface.measurable_projection Γ (hU i).measurableSet)
          (fun i j hij => (hD hij).preimage _) hloc a 0)
    refine hsum.trans ?_
    rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply sum_le_sum
    intro i _
    have hi := hE i
    rw [hMass,← ENNReal.ofReal_mul ht] at hi
    exact (mul_le_mul' le_rfl hi).trans_eq (by
      rw [← ENNReal.ofReal_mul (sq_nonneg ‖a i‖)]
      congr 1
      ring)
  · change ∀ᵐ p ∂μ, p ∉ ⋃ i, U i → (T a) p = 0
    rw [← hRep]
    filter_upwards [hw.coeFn_toLp] with p hp hNot
    rw [hp]
    exact sum_eq_zero (fun i _ => by rw [hZ i p (fun hi => hNot (mem_iUnion.mpr ⟨i,hi⟩)),mul_zero])

/-- The original disjoint open pants regions furnish a trial space on the
complete surface. Intersecting with the constant-perpendicular space
costs at most one dimension. -/
theorem exists_actual_short_pants_ambient_trial_span [IsFiniteMeasure μ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {k : ℕ} (U : Fin k → Set (OrbitSurface Γ)) (c : Fin k → Classes.Primitive Γ)
    (hU : ∀ i, IsOpen (U i)) (hFront : ∀ i, frontier (U i) = Classes.trace Γ (c i))
    (hD : Pairwise fun i j => Disjoint (U i) (U j))
    (t : ℝ) (ht : 0 ≤ t) (u : Fin k → OrbitSurface Γ → ℝ)
    (hLip : ∀ i, LipschitzWith 1 (u i)) (hBd : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1)
    (hZero : ∀ i x, x ∉ U i → u i x = 0)
    (hN : ∀ i, 5 ≤ ∫⁻ x, ENNReal.ofReal (u i x ^ 2) ∂μ)
    (hE : ∀ i, weakEnergy Γ (fun x => (u i x : ℂ)) ≤ ENNReal.ofReal t *
      ∫⁻ x, ENNReal.ofReal (u i x ^ 2) ∂μ) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧
      k - 1 ≤ Module.finrank ℂ V ∧ V ≤ (ActualOperator.laplacian Γ hG).kerᗮ ∧
      ∀ x ∈ V, ActualDualEnergy.energy Γ hG x ≤ ENNReal.ofReal (t * ‖x‖ ^ 2) ∧
        ∀ᵐ p ∂μ, p ∉ ⋃ i, U i → (x : H) p = 0 := by
  obtain ⟨_,W,V,_,_,_,hFinite,hDim,hInc,hPerp,hTrials⟩ :=
    exists_actual_short_pants_ambient_trial_spaces Γ hG U c hU hFront hD t ht u hLip hBd hZero hN hE
  exact ⟨V,hFinite,hDim,hPerp,fun x hx => hTrials x (hInc hx)⟩

end WP.V5.Spectral.ShortPantsResidual
