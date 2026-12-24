import Papers.WP.Proof.Local.GreenLocalBump
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitUnitSource
import Batteries.Tactic.OpenPrivate

/-! Localization of the weak Green identity on the original quotient.
Successive bump products remove one member of a finite support cover
at each step and leave the tests constant in a neighborhood of the pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

open private quotientGradientPair_continuousOn test_pair_zero_of_eventually_const
  from Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitUnitSource

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem liftConstGerm (v : OrbitSurface Γ → ℝ) (z : ℍ) (a : ℝ)
    (h : v =ᶠ[𝓝 (OrbitSurface.projection Γ z)] fun _ => a) :
    realComplexLift Γ v =ᶠ[𝓝 (z : ℂ)] fun _ => a := by
  change ∀ᶠ w in 𝓝 (z : ℂ), realComplexLift Γ v w = a
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z, Filter.eventually_map]
  filter_upwards [(OrbitSurface.continuous_projection Γ).continuousAt.eventually h] with w hw
  exact (realComplexLift_projection Γ v w).trans hw

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem liftProduct (v b : OrbitSurface Γ → ℝ) :
    realComplexLift Γ (v * b) = realComplexLift Γ v * realComplexLift Γ b := by
  funext z
  simp only [realComplexLift, V5.Task2.CriticalMoving.ActualPDE.zeroExtendedLift, Pi.mul_apply]
  split <;> simp

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem liftDifference (v b : OrbitSurface Γ → ℝ) :
    realComplexLift Γ (v - b) = realComplexLift Γ v - realComplexLift Γ b := by
  funext z
  simp only [realComplexLift, V5.Task2.CriticalMoving.ActualPDE.zeroExtendedLift, Pi.sub_apply]
  split <;> simp

variable (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ)
  (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
    HarmonicAt (realComplexLift Γ u) (z : ℂ))

private def unitPair (v : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) :=
  quotientGradientPair Γ (U \ {o}) u v
    (fun z hz => (hHarmonic z hz).1.differentiableAt (by norm_num))
    (fun z _ => (hv z).differentiableAt (by norm_num))

private theorem unitPair_integrable (hU : IsOpen U) (v : OrbitSurface Γ → ℝ)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ U)
    (he : v =ᶠ[𝓝 o] fun _ => v o)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) :
    IntegrableOn (unitPair Γ U o u hHarmonic v hv) (U \ {o}) (OrbitSurface.area Γ) := by
  let O := U \ {o}
  let F := unitPair Γ U o u hHarmonic v hv
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  obtain ⟨V, hV, hVo, hoV⟩ := _root_.mem_nhds_iff.mp
    (show {q | v q = v o} ∈ 𝓝 o from he)
  let K := tsupport v \ V
  have hK : IsCompact K := hc.isCompact.of_isClosed_subset
    ((isClosed_tsupport v).sdiff hVo) sdiff_subset
  have hk : K ⊆ O := fun _ hx => ⟨hs hx.1, fun heq => hx.2 (heq.symm ▸ hoV)⟩
  have hcont : ContinuousOn F O := quotientGradientPair_continuousOn Γ O hO u v
    (fun z hz => (hHarmonic z hz).1.of_le (by norm_num)) (fun z _ => hv z)
  have hi : IntegrableOn F K (OrbitSurface.area Γ) :=
    (hcont.mono hk).integrableOn_compact hK
  have hsupp : EqOn F (fun _ => 0) (O \ K) := by
    intro q hq
    by_cases hqV : q ∈ V
    · exact test_pair_zero_of_eventually_const Γ O u v _ _ q hq.1 (v o)
        (by filter_upwards [hVo.mem_nhds hqV] with x hx; exact hV hx)
    · have hn : q ∉ tsupport v := fun hh => hq.2 ⟨hh, hqV⟩
      exact test_pair_zero_of_eventually_const Γ O u v _ _ q hq.1 0
        (notMem_tsupport_iff_eventuallyEq.mp hn)
  have hz : IntegrableOn F (O \ K) (OrbitSurface.area Γ) :=
    (integrableOn_congr_fun hsupp (hO.measurableSet.diff hK.measurableSet)).mpr integrableOn_zero
  exact (hi.union hz).mono_set (fun q hq => or_iff_not_imp_left.mpr fun hn => ⟨hq, hn⟩)

private theorem unitPair_subtract (hU : IsOpen U) (v w : OrbitSurface Γ → ℝ)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ))
    (hw : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ w) (z : ℂ))
    (hd : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ (v - w)) (z : ℂ))
    (hi : IntegrableOn (unitPair Γ U o u hHarmonic v hv) (U \ {o}) (OrbitSurface.area Γ))
    (hj : IntegrableOn (unitPair Γ U o u hHarmonic w hw) (U \ {o}) (OrbitSurface.area Γ)) :
    (∫ x in U \ {o}, unitPair Γ U o u hHarmonic (v - w) hd x ∂OrbitSurface.area Γ) =
    (∫ x in U \ {o}, unitPair Γ U o u hHarmonic v hv x ∂OrbitSurface.area Γ) -
    (∫ x in U \ {o}, unitPair Γ U o u hHarmonic w hw x ∂OrbitSurface.area Γ) := by
  rw [← integral_sub hi hj]
  apply setIntegral_congr_fun (hU.sdiff isClosed_singleton).measurableSet
  intro q hq
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  dsimp only
  unfold unitPair
  rw [quotientGradientPair_projection Γ _ u (v - w) _ _ z hq,
    quotientGradientPair_projection Γ _ u v _ _ z hq,
    quotientGradientPair_projection Γ _ u w _ _ z hq,
    liftDifference, ((hv z).differentiableAt one_ne_zero).hasFDerivAt.sub
      ((hw z).differentiableAt one_ne_zero).hasFDerivAt |>.fderiv]
  simp only [sub_apply]
  ring

/-- Each point has a cutoff supported inside any prescribed neighborhood
and constant near the distinguished pole. -/
private theorem bumpWithPole (D : Set (OrbitSurface Γ)) (q : OrbitSurface Γ)
    (hq : D ∈ 𝓝 q) :
    ∃ b : OrbitSurface Γ → ℝ, tsupport b ⊆ D ∧
      (∀ᶠ x in 𝓝 q, b x = 1) ∧ (b =ᶠ[𝓝 o] fun _ => b o) ∧
      ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ b) (z : ℂ) := by
  by_cases he : q = o
  · subst q
    obtain ⟨b, _, _, hS, hE, hC⟩ :=
      greenLocalBump Γ (interior D) isOpen_interior o (mem_interior_iff_mem_nhds.mpr hq)
    exact ⟨b, hS.trans interior_subset, hE, by rw [hE.self_of_nhds]; exact hE, hC⟩
  · have hq' : q ∈ interior D \ {o} := ⟨mem_interior_iff_mem_nhds.mpr hq, he⟩
    obtain ⟨b, _, _, hS, hE, hC⟩ := greenLocalBump Γ (interior D \ {o})
      (isOpen_interior.sdiff isClosed_singleton) q hq'
    have hn : o ∉ tsupport b := fun ho => (hS ho).2 rfl
    have hzero := notMem_tsupport_iff_eventuallyEq.mp hn
    refine ⟨b, (hS.trans sdiff_subset).trans interior_subset, hE, ?_, hC⟩
    rw [hzero.self_of_nhds]
    exact hzero

/-- The local weak equations imply the original distributional identity
for every compactly supported test, using a finite cover of its support. -/
theorem hasGreenUnitSource_of_local (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hlocal : ∀ q ∈ U, ∃ W ∈ 𝓝 q, W ⊆ U ∧
      ∀ v : OrbitSurface Γ → ℝ, HasCompactSupport v → tsupport v ⊆ W →
        (v =ᶠ[𝓝 o] fun _ => v o) →
        ∀ hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ),
          (∫ x in U \ {o}, quotientGradientPair Γ (U \ {o}) u v
            (fun z hz => (hHarmonic z hz).1.differentiableAt (by norm_num))
            (fun z _ => (hv z).differentiableAt (by norm_num)) x
            ∂OrbitSurface.area Γ) = v o) :
    HasGreenUnitSource Γ U o u hHarmonic := by
  classical
  choose W hW hWU hd using fun q : U => hlocal q q.property
  choose b hS hE hP hB using fun q : U => bumpWithPole Γ o (W q) q.val (hW q)
  let V : U → Set (OrbitSurface Γ) := fun q => interior {x | b q x = 1}
  have hsub (q : U) : q.val ∈ V q := mem_interior_iff_mem_nhds.mpr (hE q)
  have hfin (s : Finset U) :
      ∀ v : OrbitSurface Γ → ℝ, HasCompactSupport v → tsupport v ⊆ U →
        (v =ᶠ[𝓝 o] fun _ => v o) → tsupport v ⊆ ⋃ i ∈ s, V i →
        ∀ hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ),
          (∫ x in U \ {o}, unitPair Γ U o u hHarmonic v hv x ∂OrbitSurface.area Γ) = v o := by
    induction s using Finset.induction_on with
    | empty =>
      intro v hc _ he hcov hv
      apply hd ⟨o, ho⟩ v hc _ he hv
      apply hcov.trans
      simp
    | @insert i s _ ih =>
      intro v hc hs he hcov hv
      let w := v * b i
      have hwc : HasCompactSupport w := hc.mul_right
      have hws : tsupport w ⊆ W i :=
        (tsupport_mul_subset_right (f := v) (g := b i)).trans (hS i)
      have hwe : w =ᶠ[𝓝 o] fun _ => w o := he.mul (hP i)
      have hw (z : ℍ) : ContDiffAt ℝ 1 (realComplexLift Γ w) (z : ℂ) := by
        rw [show w = v * b i from rfl, liftProduct]
        exact (hv z).mul (hB i z)
      have hdiff (z : ℍ) : ContDiffAt ℝ 1 (realComplexLift Γ (v - w)) (z : ℂ) := by
        rw [liftDifference]
        exact (hv z).sub (hw z)
      have hrest : tsupport (v - w) ⊆ tsupport v :=
        (tsupport_sub v w).trans (union_subset Subset.rfl
          (tsupport_mul_subset_left (f := v) (g := b i)))
      have hrestcov : tsupport (v - w) ⊆ ⋃ j ∈ s, V j := by
        intro x hx
        have hx' := hcov (hrest hx)
        simp only [Finset.set_biUnion_insert] at hx'
        refine hx'.resolve_left fun h => ?_
        apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
        filter_upwards [isOpen_interior.mem_nhds h] with y hy
        have hby : b i y = 1 := by
          change y ∈ {x | b i x = 1}
          exact interior_subset hy
        simp [w, hby]
      have hsmall := ih (v - w) (hc.sub hwc) (hrest.trans hs) (he.sub hwe) hrestcov hdiff
      have hid := unitPair_subtract Γ U o u hHarmonic hU v w hv hw hdiff
        (unitPair_integrable Γ U o u hHarmonic hU v hc hs he hv)
        (unitPair_integrable Γ U o u hHarmonic hU w hwc (hws.trans (hWU i)) hwe hw)
      have hi : (∫ x in U \ {o}, unitPair Γ U o u hHarmonic w hw x ∂OrbitSurface.area Γ)
          = w o := hd i w hwc hws hwe hw
      rw [hid, hi, Pi.sub_apply] at hsmall
      exact sub_left_inj.mp hsmall
  intro v hc hs he hv
  have hcover : tsupport v ⊆ ⋃ i, V i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hs hx⟩, hsub ⟨x, hs hx⟩⟩
  obtain ⟨s, hcov⟩ := hc.isCompact.elim_finite_subcover V (fun _ => isOpen_interior) hcover
  have hv' (z : ℍ) : ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ) := by
    by_cases hz : OrbitSurface.projection Γ z ∈ U
    · by_cases hzo : OrbitSurface.projection Γ z = o
      · have h : v =ᶠ[𝓝 (OrbitSurface.projection Γ z)] fun _ => v o := by rwa [hzo]
        exact contDiffAt_const.congr_of_eventuallyEq (liftConstGerm Γ v z (v o) h)
      · exact hv z ⟨hz, hzo⟩
    · have h : OrbitSurface.projection Γ z ∉ tsupport v := fun h => hz (hs h)
      exact contDiffAt_const.congr_of_eventuallyEq
        (liftConstGerm Γ v z 0 (notMem_tsupport_iff_eventuallyEq.mp h))
  exact hfin s v hc hs he hcov hv'

end WP.V5.Local.ConformalWitness.AnchoredHull
