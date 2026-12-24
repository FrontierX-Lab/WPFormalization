import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPeriodicPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedPlanarReturn
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualInnermostRailReturn
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiReturnCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc

noncomputable section ActualCleanReturnAtMargins

/-! Original projected exclusions survive every suitable choice of
time margins for an actual innermost charted cap. -/

set_option autoImplicit false

open Function Metric Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "π" => OrbitSurface.projection Γ

/-- An original simple lift can meet the projected clean cap only on
its chosen returning arc, independently of how the two outer time
margins are chosen in that original period. -/
theorem actual_clean_return_cap_disjoint_projected_outer_of_margins
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hProj : ∀ t : unitInterval, π (q t.val)=f.map t)
    (γ : Γ) (hDeck : ∀ t, q (t+1)=γ • q t)
    (p : ℝ → ℍ) {u v : ℝ} (huv : u<v)
    (R : OriginalFermiRailReturn Γ q p u v) (K : Set ℍ)
    (hFront : frontier K = (fun t : ℝ => R.deck • q t) '' Icc R.start R.finish ∪ p '' Icc u v)
    (hInt : Disjoint (π '' interior K) f.trace)
    (hRail : Disjoint (Ioo u v) ((π ∘ p) ⁻¹' f.trace))
    (a b : ℝ) (ha : a<R.start) (hb : R.finish<b) :
    Disjoint (π '' K) ((π ∘ q) '' Icc b (a+1)) := by
  have hTrace : range (π ∘ q) = f.trace := original_lift_projected_trace_eq f q hProj γ hDeck
  have hNo (t : ℝ) (ht : t ∈ Icc b (a + 1)) (s : ℝ) (hs : s ∈ Icc R.start R.finish) :
      π (q t) ≠ π (q s) := by
    intro he
    obtain ⟨n, hn⟩ := exists_integer_shift_of_original_simple_projection_eq f hf q hProj γ hDeck he.symm
    have hN₁ : (0 : ℝ) < n := by linarith [ht.1, hs.2]
    have hN₂ : (n : ℝ) < 1 := by linarith [ht.2, hs.1]
    have hn₁ : (0 : ℤ) < n := by exact_mod_cast hN₁
    have hn₂ : n < (1 : ℤ) := by exact_mod_cast hN₂
    omega
  apply disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ ⟨t, ht, he⟩
  have htTrace : π (q t) ∈ f.trace := hTrace ▸ mem_range_self (f := π ∘ q) t
  have hy : π x ∈ f.trace := he ▸ htTrace
  have hxF : x ∈ frontier K := by
    refine ⟨subset_closure hx, fun hi => ?_⟩
    exact disjoint_left.mp hInt (mem_image_of_mem π hi) hy
  rw [hFront] at hxF
  rcases hxF with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact hNo t ht s hs (he.trans (OrbitSurface.projection_smul Γ R.deck (q s)))
  · have hEnd : s = u ∨ s = v := by
      by_cases hu : s = u
      · exact Or.inl hu
      by_cases hv : s = v
      · exact Or.inr hv
      exact False.elim (disjoint_left.mp hRail
        ⟨lt_of_le_of_ne hs.1 (fun he => hu he.symm), lt_of_le_of_ne hs.2 hv⟩ hy)
    have hsU : R.start ∈ Icc R.start R.finish := left_mem_Icc.mpr R.ordered.le
    have hsV : R.finish ∈ Icc R.start R.finish := right_mem_Icc.mpr R.ordered.le
    have hFoot {w τ : ℝ} (hτ : τ ∈ Icc R.start R.finish) (h : R.deck • q τ = p w)
        (he' : π (q t) = π (p w)) : False :=
      hNo t ht τ hτ (he'.trans ((congrArg π h).symm.trans
        (OrbitSurface.projection_smul Γ R.deck (q τ))))
    rcases hEnd with rfl | rfl <;> rcases R.feet with h | h
    · exact hFoot hsU h.1 he
    · exact hFoot hsV h.2 he
    · exact hFoot hsV h.2 he
    · exact hFoot hsU h.1 he

/-- The narrower activity sheet of an actual charted innermost cap
has a simply shaped exterior, while the chosen larger original window
tracks both margins and the entire literal deck-translated old arc. -/
theorem exists_actual_clean_return_nested_sheets
    {P : Type*} [MetricSpace P] [ProperSpace P]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q) (hProj : ∀ t : unitInterval, π (q t.val)=f.map t)
    (γ : Γ) (hDeck : ∀ t, q (t+1)=γ • q t)
    (p : ℝ → ℍ) {u v : ℝ} (huv : u<v)
    (R : OriginalFermiRailReturn Γ q p u v) (e : ℂ ≃ₜ ℍ) (c : ℍ ≃ₜ P)
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (ε : ℝ) (hε : 0<ε) :
    let K := e '' closedBall (0 : ℂ) 1
    let q' (t : ℝ) := R.deck • q t
    K ⊆ Ω →
    frontier K = q' '' Icc R.start R.finish ∪ p '' Icc u v →
    Disjoint (π '' interior K) f.trace →
    Disjoint (Ioo u v) ((π ∘ p) ⁻¹' f.trace) →
    ∃ (a b A B : ℝ) (W : Set ℍ),
      R.start-ε<A ∧ B<R.finish+ε ∧ A<a ∧ a<R.start ∧ R.finish<b ∧ b<B ∧ B<A+1 ∧
      IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧
      q' '' Icc A B ⊆ Ω ∧ q' '' Icc a b ⊆ W ∧
      Disjoint (π '' W) ((π ∘ q') '' Icc B (A+1)) ∧
      IsPreconnected (c '' W)ᶜ ∧ ¬ Bornology.IsBounded (c '' W)ᶜ := by
  let K := e '' closedBall (0 : ℂ) 1
  let q' (t : ℝ) := R.deck • q t
  dsimp only
  intro hK hF hI hR
  have hq' : Continuous q' := (continuous_const_smul (R.deck : SL(2,ℝ))).comp hq
  have hKClosed : IsClosed K := ((isCompact_closedBall (0 : ℂ) 1).image e.continuous).isClosed
  have hArm : q' '' Icc R.start R.finish ⊆ K := by
    intro x hx
    have h : x ∈ frontier K := hF.symm ▸ Or.inl hx
    exact hKClosed.closure_eq ▸ h.1
  have hπq' : π ∘ q' = π ∘ q := funext fun t => OrbitSurface.projection_smul Γ R.deck (q t)
  refine exists_nested_clean_cap_sheets_and_original_time_windows π (OrbitSurface.continuous_projection Γ)
    q' hq' e c K Ω hΩ rfl hK R.ordered R.short hε hArm ?_
  intro A B hAu hvB _
  rw [hπq']
  exact actual_clean_return_cap_disjoint_projected_outer_of_margins f hf q hProj γ hDeck p huv R K
    hF hI hR A B hAu hvB


end WP.Spectral.RelativeGeodesic

end ActualCleanReturnAtMargins

noncomputable section SignedRegularFermiReturnMargins

/-! A transverse crossing pair selects the actual side and supplies
strict outer signs on one period-compatible padded window. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Function Metric Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

/-- The signed Fermi functional of a regular return has a fixed
nonzero sign on the active arc and opposite signs in genuine exterior
margins. The signed level remains the same physical rail. -/
theorem exists_signed_regular_fermi_return_margins
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) {u v r : ℝ} (huv : u<v)
    (hu : (f u).im=r) (hv : (f v).im=r)
    (hDu : deriv (fun x => (f x).im) u≠0) (hDv : deriv (fun x => (f x).im) v≠0)
    (hOpen : ∀ x∈Ioo u v, (f x).im≠r) :
    ∃ (σ ε : ℝ), σ≠0 ∧ 0<ε ∧
      let L : ℂ →L[ℝ] ℝ := σ • Complex.imCLM
      let θ := σ*r
      Surjective L ∧
      (∀ x∈Ioo u v, θ<L (f x)) ∧
      ∀ x∈Ioo (u-ε) (v+ε), x∉Icc u v → L (f x)<θ := by
  let R (x : ℝ) := (f x).im
  let d₀ (x : ℝ) := R x-r
  have hR : ContDiff ℝ 1 R := Complex.imCLM.contDiff.comp hf
  have hd₀ : ContDiff ℝ 1 d₀ := hR.sub contDiff_const
  let m := (u+v)/2
  have hm : m∈Ioo u v := by dsimp [m]; constructor <;> linarith
  have hNonzero (x : ℝ) (hx : x∈Ioo u v) : d₀ x≠0 := sub_ne_zero.mpr (hOpen x hx)
  obtain ⟨σ,hσ,hPositive⟩ : ∃ σ : ℝ, σ≠0 ∧ ∀ x∈Ioo u v, 0<σ*d₀ x := by
    have hSame (x : ℝ) (hx : x∈Ioo u v) :=
      WP.Geometry.HyperbolicModel.FiniteCut.same_strict_sign (convex_Ioo _ _).isPreconnected d₀ hd₀.continuous.continuousOn hNonzero m x hm hx
    rcases lt_or_gt_of_ne (hNonzero m hm) with h | h
    · refine ⟨-1, by norm_num, fun x hx => ?_⟩
      simpa only [neg_one_mul,neg_pos] using ((hSame x hx).resolve_left (fun h' => h.not_gt h'.1)).2
    · refine ⟨1,one_ne_zero,fun x hx => ?_⟩
      simpa only [one_mul] using ((hSame x hx).resolve_right (fun h' => h.not_gt h'.1)).2
  let d (x : ℝ) := σ * d₀ x
  have hd : ContDiff ℝ 1 d := contDiff_const.mul hd₀
  have hD (x : ℝ) : deriv d x=σ*deriv R x :=
    ((((hR.differentiable one_ne_zero x).hasDerivAt).sub_const r).const_mul σ).deriv
  have hdu : d u=0 := by simp only [d,d₀,R,hu,sub_self,mul_zero]
  have hdv : d v=0 := by simp only [d,d₀,R,hv,sub_self,mul_zero]
  obtain ⟨hPast,hFuture⟩ := eventually_negative_beyond_transverse_positive_return
    d hd huv hdu hdv (by rw [hD]; exact mul_ne_zero hσ hDu) (by rw [hD]; exact mul_ne_zero hσ hDv)
    hPositive
  obtain ⟨εu,hεu,hU⟩ := Metric.mem_nhds_iff.mp hPast
  obtain ⟨εv,hεv,hV⟩ := Metric.mem_nhds_iff.mp hFuture
  let ε := min εu εv
  let L : ℂ →L[ℝ] ℝ := σ • Complex.imCLM
  let θ := σ*r
  have hε : 0<ε := lt_min hεu hεv
  have hL : ∀ z : ℂ, L z=σ*z.im := fun _ => rfl
  have hBridge (x : ℝ) : d x=L (f x)-θ := by
    rw [hL]
    dsimp [θ,d,d₀,R]
    ring
  refine ⟨σ,ε,hσ,hε,?_,?_,?_⟩
  · intro y
    refine ⟨⟨0,y/σ⟩,?_⟩
    change σ*(y/σ)=y
    field_simp
  · intro x hx
    have h : 0<d x := hPositive x hx
    rw [hBridge] at h
    exact sub_pos.mp h
  · intro x hx hOut
    suffices h : d x<0 by
      rw [hBridge] at h
      exact sub_neg.mp h
    by_cases h : x<u
    · apply hU _ h
      rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h.le)]
      have hε' : ε≤εu := min_le_left _ _
      linarith [hx.1]
    have h' : v<x := lt_of_not_ge (fun he => hOut ⟨le_of_not_gt h,he⟩)
    apply hV _ h'
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h'.le)]
    have hε' : ε≤εv := min_le_right _ _
    linarith [hx.2]


end WP.Spectral.RelativeGeodesic

end SignedRegularFermiReturnMargins

noncomputable section ActualMobiusRegularLift

/-! A fixed original deck translate keeps the literal parameter
regular under its Möbius action. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle

namespace WP.Spectral.RelativeGeodesic

private theorem contDiffAt_actual_mobius (g : SL(2, ℝ)) (z : ℍ) :
    ContDiffAt ℝ ∞ (mobiusComplex g) (z : ℂ) := by
  have h : AnalyticAt ℂ (mobiusComplex g) (z : ℂ) :=
    UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ g) (by simp) z
  have hC : ContDiffAt ℂ ∞ (mobiusComplex g) (z : ℂ) := h.contDiffAt
  exact hC.restrict_scalars ℝ

/-- A genuine original SL action transports the regular lifted arc
with the same real parameter; inverse Möbius action preserves
nonvanishing velocity. -/
theorem contDiff_regular_actual_mobius_lift
    (g : SL(2, ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0) :
    let p (x : ℝ) := g • q x
    ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ ∀ x, deriv (fun y => (p y : ℂ)) x≠0 := by
  let p (x : ℝ) := g • q x
  have hp : ContDiff ℝ ∞ (fun x => (p x : ℂ)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have h := (contDiffAt_actual_mobius g (q x)).comp x hq.contDiffAt
    simpa only [p,mobiusComplex,Function.comp_def,UpperHalfPlane.ofComplex_apply] using h
  refine ⟨hp,?_⟩
  intro x hZero
  have hInverse : mobiusComplex g⁻¹ ∘ (fun y => (p y : ℂ)) = fun y => (q y : ℂ) := by
    funext y
    change ((g⁻¹ • (UpperHalfPlane.ofComplex (p y : ℂ) : ℍ) : ℍ) : ℂ) = (q y : ℂ)
    rw [UpperHalfPlane.ofComplex_apply, show p y=g • q y from rfl,inv_smul_smul]
  have hDiff := (((contDiffAt_actual_mobius g⁻¹ (p x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    ((hp.differentiable (by simp) x).hasDerivAt)).deriv
  rw [hInverse,hZero,map_zero] at hDiff
  exact hReg x hDiff


end WP.Spectral.RelativeGeodesic

end ActualMobiusRegularLift

noncomputable section ActualPeriodicRegularReturnOfSeparatedCap

/-! An actual regular returning arc and its separated clean capped
neighborhood yield a strict decrease in the unchanged physical period. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Remove a separated periodic return through a smooth physical sheet. -/
theorem exists_actual_periodic_regular_return_motion_of_separated_cap_in_chart
    (e : ℍ ≃ₜ ℂ) (hInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (hFwd : ∀ z : ℍ, ContDiffAt ℝ ∞ (fun w : ℂ => e (UpperHalfPlane.ofComplex w)) (z : ℂ)) (q : ℝ → ℍ) (γ : Γ) (hDeck : ∀ x, q (x+1)=γ • q x)
    (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    (heq : ContDiff ℝ ∞ (e ∘ q))
    (rail : Set (OrbitSurface Γ)) (L : ℂ →L[ℝ] ℝ) (hL : Surjective L) (θ : ℝ)
    {A a l c u v d r b B : ℝ}
    (hAa : A<a) (hal : a<l) (hlc : l<c) (hcu : c<u) (huv : u<v) (hvd : v<d)
    (hdr : d<r) (hrb : r<b) (hbB : b<B) (hShort : B<A+1)
    (hSimple : InjOn q (Icc A B))
    (hProjSimple : InjOn (OrbitSurface.projection Γ ∘ q) (Ico (0 : ℝ) 1))
    (V W D : Set ℍ) (hV : IsOpen V) (hW : IsOpen W) (hD : IsOpen D)
    (hDW : D ⊆ W) (hWV : W ⊆ V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hVIn : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (hQ : q '' Icc A B ⊆ V) (hQW : q '' Icc a b ⊆ W) (hQD : q '' Icc c d ⊆ D)
    (hRemoteD : q '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    let π := OrbitSurface.projection Γ
    let f := e ∘ q
    let E := (π ∘ q) ⁻¹' rail
    (∀ z∈V, π z∈rail → L (e z)=θ) →
    Disjoint (π '' W) ((π ∘ q) '' Icc B (A+1)) →
    (Ico (0 : ℝ) 1 ∩ E).Finite →
    π (q u) ∈ rail → π (q v) ∈ rail →
    (∀ x∈Ioo u v, θ<L (f x)) →
    (∀ x∈Icc A B, x∉Icc u v → L (f x)<θ) →
    segment ℝ (f v) (f u) ⊆ e '' D →
    IsPreconnected (complexToPolygonPlane '' (e '' D))ᶜ →
    ¬ Bornology.IsBounded (complexToPolygonPlane '' (e '' D))ᶜ →
    ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=γ • p x) ∧
      ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
      (∀ x∈Icc A B, π (p x)∉rail) ∧
      (∀ x∈Icc B (A+1), p x=q x) ∧
      (∀ (t : unitInterval) z, z∈fixed → M.coverLift (t,z)=z) ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).Finite ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).ncard+2=(Ico (0 : ℝ) 1 ∩ E).ncard := by
  let π := OrbitSurface.projection Γ
  let f := e ∘ q
  let E := (π ∘ q) ⁻¹' rail
  let U := e '' V
  let Wc := e '' W
  let Dc := e '' D
  dsimp only
  intro hRail hRemote hFin hPu hPv hAbove hBelow hChord hPre hUnbound
  have hAB : Icc a b ⊆ Icc A B := Icc_subset_Icc hAa.le hbB.le
  have hUV : Icc u v ⊆ Icc A B := Icc_subset_Icc (by linarith) (by linarith)
  have huJ : u∈Icc A B := hUV (left_mem_Icc.mpr huv.le)
  have hvJ : v∈Icc A B := hUV (right_mem_Icc.mpr huv.le)
  have hOld : E ∩ Icc A B = {u,v} := by
    ext x
    constructor
    · intro hx
      have hEq : L (f x)=θ := hRail (q x) (hQ (mem_image_of_mem q hx.2)) hx.1
      by_cases h : x∈Icc u v
      · by_cases hU : x=u
        · exact Or.inl hU
        by_cases hV' : x=v
        · exact Or.inr hV'
        exact ((hAbove x ⟨lt_of_le_of_ne h.1 (Ne.symm hU),lt_of_le_of_ne h.2 hV'⟩).ne hEq.symm).elim
      exact ((hBelow x hx.2 h).ne hEq).elim
    · intro hx
      change x=u ∨ x=v at hx
      rcases hx with rfl | rfl
      · exact ⟨hPu,huJ⟩
      exact ⟨hPv,hvJ⟩
  have hf : ContDiff ℝ ∞ f := heq
  have hI : InjOn f (Icc A B) := fun _ hx _ hy hh => hSimple hx hy (e.injective hh)
  have hFreg (x : ℝ) : deriv f x≠0 := by
    let ψ (z : ℂ) := (e.symm z : ℂ)
    have hψ : ContDiff ℝ ∞ ψ := hInv
    have he : ψ ∘ f = fun x => (q x : ℂ) := by funext t; simp only [ψ,f,Function.comp_def,e.symm_apply_apply]
    intro hh
    have hd := ((hψ.differentiable (by simp) (f x)).hasFDerivAt.comp_hasDerivAt x
      ((hf.differentiable (by simp) x).hasDerivAt)).deriv
    rw [he,hh,map_zero] at hd
    exact hReg x hd
  have hOldU : f '' Icc A B ⊆ U := by rw [show f=e ∘ q from rfl,image_comp]; exact image_mono hQ
  have hOldW : f '' Icc a b ⊆ Wc := by rw [show f=e ∘ q from rfl,image_comp]; exact image_mono hQW
  have hOldD : f '' Icc c d ⊆ Dc := by rw [show f=e ∘ q from rfl,image_comp]; exact image_mono hQD
  have hOldRel : f '' (Icc A B \ Ioo l r) ⊆ (closure Dc)ᶜ := by
    rw [show f=e ∘ q from rfl,image_comp,show closure Dc=e '' closure D from (e.image_closure D).symm,
      ←e.image_compl]
    exact image_mono hRemoteD
  obtain ⟨ζ,hζ,hM⟩ := exists_actual_periodic_cut_motion_to_smoothed_return_in_chart
    V W hV hW hInj hVIn e hInv hFwd q γ hDeck hq hReg heq hAB huv hShort hSimple hProjSimple
    hQ hQW fixed hFixed rail L θ hRail hRemote hFin hOld
  obtain ⟨F,hF,hSame,hNear,hSafe,hStrict⟩ := exists_smooth_regular_rail_escape_from_separated_cap
    f hf hAa hal hlc hcu huv hvd hdr hrb hbB hζ hI (fun x _ => hFreg x)
    U Wc Dc (e.isOpenMap _ hV) (e.isOpenMap _ hW) (e.isOpenMap _ hD)
    (image_mono hDW) (image_mono hWV) hOldU hOldW hOldD hOldRel L hL θ
    (hRail _ (hQ (mem_image_of_mem q huJ)) hPu) (hRail _ (hQ (mem_image_of_mem q hvJ)) hPv)
    hAbove hBelow hChord ⟨hPre,hUnbound⟩
  have hNear' (x : ℝ) (hx : x∈Icc a b) := hNear x (hAB hx)
  obtain ⟨M,p,hp,hpDeck,hpC,hpR,hpS,hpWindow,hpOuter,hKeep,hCount,hCountEq⟩ :=
    hM F hF hSame hNear' hSafe hStrict
  refine ⟨M,p,hp,hpDeck,hpC,hpR,hpS,?_,hpOuter,hKeep,hCount,hCountEq⟩
  intro x hx
  rw [hpWindow x hx]
  exact not_mem_actual_projected_rail_of_chart_strict_side V e rail L θ hRail (F (1,x))
    ((hSafe 1).2.2.1 hx) (hStrict x hx)

/-- A regular transverse return in an actual single-rail sheet removes
exactly two crossings under one compact cut isotopy, with the whole
original parametrization and original deck law tracked. The open
neighborhoods and the two exterior collars come from the clean cap. -/
theorem exists_actual_periodic_regular_return_motion_of_separated_cap
    (frame : SL(2, ℝ)) (q : ℝ → ℍ) (γ : Γ) (hDeck : ∀ x, q (x+1)=γ • q x)
    (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    (rail : Set (OrbitSurface Γ)) (L : ℂ →L[ℝ] ℝ) (hL : Surjective L) (θ : ℝ)
    {A a l c u v d r b B : ℝ}
    (hAa : A<a) (hal : a<l) (hlc : l<c) (hcu : c<u) (huv : u<v) (hvd : v<d)
    (hdr : d<r) (hrb : r<b) (hbB : b<B) (hShort : B<A+1)
    (hSimple : InjOn q (Icc A B))
    (hProjSimple : InjOn (OrbitSurface.projection Γ ∘ q) (Ico (0 : ℝ) 1))
    (V W D : Set ℍ) (hV : IsOpen V) (hW : IsOpen W) (hD : IsOpen D)
    (hDW : D ⊆ W) (hWV : W ⊆ V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hVIn : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (hQ : q '' Icc A B ⊆ V) (hQW : q '' Icc a b ⊆ W) (hQD : q '' Icc c d ⊆ D)
    (hRemoteD : q '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    let π := OrbitSurface.projection Γ
    let e := originalFermiSecantChart frame
    let f := e ∘ q
    let E := (π ∘ q) ⁻¹' rail
    (∀ z∈V, π z∈rail → L (e z)=θ) →
    Disjoint (π '' W) ((π ∘ q) '' Icc B (A+1)) →
    (Ico (0 : ℝ) 1 ∩ E).Finite →
    π (q u) ∈ rail → π (q v) ∈ rail →
    (∀ x∈Ioo u v, θ<L (f x)) →
    (∀ x∈Icc A B, x∉Icc u v → L (f x)<θ) →
    segment ℝ (f v) (f u) ⊆ e '' D →
    IsPreconnected (complexToPolygonPlane '' (e '' D))ᶜ →
    ¬ Bornology.IsBounded (complexToPolygonPlane '' (e '' D))ᶜ →
    ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=γ • p x) ∧
      ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
      (∀ x∈Icc A B, π (p x)∉rail) ∧
      (∀ x∈Icc B (A+1), p x=q x) ∧
      (∀ (t : unitInterval) z, z∈fixed → M.coverLift (t,z)=z) ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).Finite ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' rail).ncard+2=(Ico (0 : ℝ) 1 ∩ E).ncard :=
  exists_actual_periodic_regular_return_motion_of_separated_cap_in_chart
    (originalFermiSecantChart frame) (originalFermiSecantChart_contDiff_inverse frame)
    (originalFermiSecantChart_contDiffAt_upper frame) q γ hDeck hq hReg (originalFermiSecantChart_contDiff_curve frame q hq)
    rail L hL θ hAa hal hlc hcu huv hvd hdr hrb hbB hShort hSimple hProjSimple V W D hV hW hD
    hDW hWV hInj hVIn hQ hQW hQD hRemoteD fixed hFixed


end WP.Spectral.RelativeGeodesic

end ActualPeriodicRegularReturnOfSeparatedCap
