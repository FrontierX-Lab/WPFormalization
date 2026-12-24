import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLevelFlux
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLevel
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenSmoothBoundary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The original (X.7) bound starting from the literal slab coarea and
unit-flux identities. The varying regular level, perimeter and gradient
are all those of the same native Green function. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

theorem ae_derivative_of_positive_slab_identity (v f : ℝ → ℝ)
    (hInt : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable f volume a b)
    (hSlab : ∀ a b : ℝ, 0 < a → a ≤ b → v a - v b = ∫ t in a..b, f t) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt v (-(f t)) t := by
  let b (n : ℕ) : ℝ := n + 1
  let a (n : ℕ) : ℝ := (b n)⁻¹
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have ha (n : ℕ) : 0 < a n := inv_pos.mpr (hb n)
  have hab (n : ℕ) : a n ≤ b n := by
    change (b n)⁻¹ ≤ b n
    rw [← one_div, div_le_iff₀ (hb n)]
    have h1 : 1 ≤ b n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact one_le_mul_of_one_le_of_one_le h1 h1
  have hEach (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Ioo (a n) (b n) → HasDerivAt v (-(f t)) t := by
    have h := (hInt (a n) (b n) (ha n) (hab n)).ae_hasDerivAt_integral
    rw [uIcc_of_le (hab n)] at h
    filter_upwards [h] with t ht hI
    have hD := (hasDerivAt_const t (v (a n))).sub
      (ht ⟨hI.1.le, hI.2.le⟩ (a n) ⟨le_rfl, hab n⟩)
    have hEq : v =ᶠ[𝓝 t] fun q => v (a n) - ∫ s in a n..q, f s := by
      filter_upwards [lt_mem_nhds hI.1] with q hq
      have hh := hSlab (a n) q (ha n) hq.le
      linarith
    simpa only [zero_sub] using hD.congr_of_eventuallyEq hEq
  have hAll : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n : ℕ,
      t ∈ Ioo (a n) (b n) → HasDerivAt v (-(f t)) t := ae_all_iff.mpr hEach
  filter_upwards [ae_restrict_of_ae hAll, ae_restrict_mem measurableSet_Ioi] with t ht hT
  obtain ⟨n, hn⟩ := exists_nat_gt (max t (t⁻¹))
  have hu : t < b n := (le_max_left t _).trans_lt (hn.trans (lt_add_one _))
  have hl : t⁻¹ < b n := (le_max_right t _).trans_lt (hn.trans (lt_add_one _))
  have htp : 0 < t := hT
  have he : a n < t := by
    change (b n)⁻¹ < t
    rw [← one_div, div_lt_iff₀ (hb n)]
    calc
      (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ htp.ne').symm
      _ < b n * t := mul_lt_mul_of_pos_right hl htp
      _ = _ := mul_comm _ _
  exact ht n ⟨he, hu⟩

private theorem ae_derivative_le_of_positive_slabs (v f : ℝ → ℝ) (hV : Antitone v)
    (hInt : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable f volume a b)
    (hSlab : ∀ a b : ℝ, 0 < a → a ≤ b → (∫ t in a..b, f t) ≤ v a - v b) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∃ d : ℝ, HasDerivAt v d t ∧ f t ≤ -d := by
  let J (t : ℝ) := -(∫ s in (1 : ℝ)..t, f s)
  have hInit (a : ℝ) (ha : 0 < a) : IntervalIntegrable f volume 1 a := by
    rcases le_total 1 a with h | h
    · exact hInt 1 a zero_lt_one h
    · exact (hInt a 1 ha h).symm
  have hJ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : J a - J b = ∫ t in a..b, f t := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (hInit a ha) (hInt a b ha hab)
    dsimp only [J]
    linarith only [hh]
  have hDerJ := ae_derivative_of_positive_slab_identity J f hInt hJ
  have hMono : Monotone (fun t => -v t) := fun a b h => neg_le_neg (hV h)
  have hDerV : ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ v t := by
    filter_upwards [hMono.ae_differentiableAt] with t ht
    have he : (fun s => - -v s) = v := funext fun _ => neg_neg _
    rw [← he]
    exact ht.neg
  have hAnti : AntitoneOn (fun t => v t - J t) (Ioi 0) := by
    intro a ha b hb hab
    have h := hSlab a b ha hab
    rw [← hJ a b ha hab] at h
    change v b - J b ≤ v a - J a
    linarith only [h]
  filter_upwards [ae_restrict_of_ae hDerV, hDerJ, ae_restrict_mem measurableSet_Ioi] with t hv hj ht
  have ht' : 0 < t := ht
  let s := t / 2
  have hs : 0 < s := half_pos ht'
  let p (x : ℝ) := v (max s x) - J (max s x)
  have hp : Antitone p := fun a b hab => hAnti (hs.trans_le (le_max_left s a))
    (hs.trans_le (le_max_left s b)) (max_le_max_left s hab)
  have hEq : p =ᶠ[𝓝 t] fun x => v x - J x := by
    filter_upwards [lt_mem_nhds (half_lt_self ht')] with x hx
    change s < x at hx
    simp [p, max_eq_right hx.le]
  have hD := hv.hasDerivAt
  have hN := ((hD.sub hj).congr_of_eventuallyEq hEq).nonpos_of_antitone hp
  exact ⟨_, hD, by linarith only [hN]⟩

private theorem ae_flux_eq_one_of_slabs (f : ℝ → ℝ)
    (hInt : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable f volume a b)
    (hUnit : ∀ a b : ℝ, 0 < a → a ≤ b → (∫ t in a..b, f t) = b - a) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), f t = 1 := by
  have h := ae_derivative_of_positive_slab_identity (fun t => -t) f hInt fun a b ha hab => by
    rw [hUnit a b ha hab]
    ring
  filter_upwards [h] with t ht
  exact neg_inj.mp (ht.unique ((hasDerivAt_id t).neg))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ)

/-- Physical area of the original superlevel set, including its pole. -/
def greenSuperlevelArea (t : ℝ) : ℝ :=
  (OrbitSurface.area Γ (positiveGreenSuperlevel U o u t)).toReal

theorem greenSuperlevelArea_antitone (hFinite : OrbitSurface.area Γ U ≠ ⊤) :
    Antitone (greenSuperlevelArea Γ U o u) := by
  intro a b hab
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top hFinite (measure_mono fun _ hq => hq.1)
  · apply measure_mono
    rintro q ⟨hq, hp | hLt⟩
    · exact ⟨hq, Or.inl hp⟩
    · exact ⟨hq, Or.inr (hab.trans_lt hLt)⟩

/-- The original outer bound follows from unit flux and the one-sided
volume coarea estimate. The full domain area profile remains monotone
through critical levels. -/
theorem actual_green_superlevel_bound_of_slab_inequalities [PreconnectedSpace U]
    (hU : IsOpen U) (hCompact : IsCompact (closure U)) (hFinite : OrbitSurface.area Γ U ≠ ⊤)
    (ho : o ∈ U) (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hIso : ∀ D : Set (OrbitSurface Γ), IsOpen D → IsConnected D → IsCompact (closure D) → o ∈ D →
      HasNativeSmoothBoundary Γ D → V ≤ (OrbitSurface.area Γ D).toReal →
      κ * (OrbitSurface.area Γ D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal) :
    let T (t : ℝ) := frontier (positiveGreenSuperlevel U o u t)
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let w := greenGradientNorm Γ U o u hHarmonic
    let F (t : ℝ) := ∫ q in T t, w q ∂H
    let I (t : ℝ) := ∫ q in T t, (w q)⁻¹ ∂H
    let v := greenSuperlevelArea Γ U o u
    (∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable F volume a b) →
    (∀ a b : ℝ, 0 < a → a ≤ b → (∫ t in a..b, F t) = b - a) →
    (∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable I volume a b) →
    (∀ a b : ℝ, 0 < a → a ≤ b → (∫ t in a..b, I t) ≤ v a - v b) →
    ∀ t, 0 < t → v t ≤ max V (κ ^ 2 * t)⁻¹ := by
  dsimp only
  intro hFInt hFlux hIInt hCoarea t ht
  let v := greenSuperlevelArea Γ U o u
  let L (s : ℝ) := positiveGreenSuperlevel U o u s
  let T (s : ℝ) := frontier (L s)
  let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
  let w := greenGradientNorm Γ U o u hHarmonic
  let F (s : ℝ) := ∫ q in T s, w q ∂H
  let I (s : ℝ) := ∫ q in T s, (w q)⁻¹ ∂H
  have hUnit : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), F s = 1 :=
    ae_flux_eq_one_of_slabs F hFInt hFlux
  have hDer : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      ∃ d : ℝ, HasDerivAt v d s ∧ I s ≤ -d :=
    ae_derivative_le_of_positive_slabs v I (greenSuperlevelArea_antitone Γ U o u hFinite) hIInt hCoarea
  have hReg := ae_restrict_of_ae (actual_green_ae_regular_level Γ U hU o u hHarmonic)
      (s := Ioi (0 : ℝ))
  have hD : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      V ≤ v s → ∃ d : ℝ, HasDerivAt v d s ∧ κ ^ 2 * (v s)^2 ≤ -d := by
    filter_upwards [hUnit, hDer, hReg, ae_restrict_mem (μ := volume) measurableSet_Ioi]
      with s hUnitS hDerS hRegS hs hLarge
    have hsPos : 0 < s := hs
    have hP := actual_green_regular_level_inverse_gradient_bound Γ U hU hCompact o ho u hCont
      hBoundary hPole hHarmonic s hsPos hRegS hUnitS
    obtain ⟨hOpen, hClosure⟩ :=
      positive_green_superlevel_open_and_closure U hU o ho u hCont hBoundary hPole s hsPos
    have hComp : IsCompact (closure (L s)) :=
      hCompact.of_isClosed_subset isClosed_closure (hClosure.trans subset_closure)
    have hConn := actual_green_positive_superlevel_connected Γ U hU hCompact o ho u hCont
      hBoundary hPole hHarmonic s hsPos
    have hSmo := actual_green_regular_superlevel_has_smooth_boundary Γ U hU o ho u
      hCont hBoundary hPole hHarmonic s hsPos hRegS
    have hL := hIso (L s) hOpen hConn hComp ⟨ho, Or.inl rfl⟩ hSmo hLarge
    have hNS : 0 ≤ κ * v s := mul_nonneg hκ.le ENNReal.toReal_nonneg
    have hSq : (κ * v s)^2 ≤ (H (T s)).toReal^2 :=
      (sq_le_sq₀ hNS ENNReal.toReal_nonneg).mpr hL
    obtain ⟨d, hds, hId⟩ := hDerS
    exact ⟨d, hds, by simpa only [mul_pow] using hSq.trans (hP.trans hId)⟩
  exact anchored_green_level_bound v V κ hV hκ ((greenSuperlevelArea_antitone Γ U o u hFinite).antitoneOn (Ici 0))
    hD t ht

/-- The previous exact-coarea form follows from the one-sided estimate. -/
theorem actual_green_superlevel_bound_of_slabs [PreconnectedSpace U]
    (hU : IsOpen U) (hCompact : IsCompact (closure U)) (hFinite : OrbitSurface.area Γ U ≠ ⊤)
    (ho : o ∈ U) (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hIso : ∀ D : Set (OrbitSurface Γ), IsOpen D → IsConnected D → IsCompact (closure D) → o ∈ D →
      V ≤ (OrbitSurface.area Γ D).toReal →
      κ * (OrbitSurface.area Γ D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal) :
    let T (t : ℝ) := frontier (positiveGreenSuperlevel U o u t)
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let w := greenGradientNorm Γ U o u hHarmonic
    let F (t : ℝ) := ∫ q in T t, w q ∂H
    let I (t : ℝ) := ∫ q in T t, (w q)⁻¹ ∂H
    let v := greenSuperlevelArea Γ U o u
    (∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable F volume a b) →
    (∀ a b : ℝ, 0 < a → a ≤ b → (∫ t in a..b, F t) = b - a) →
    (∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable I volume a b) →
    (∀ a b : ℝ, 0 < a → a ≤ b → v a - v b = ∫ t in a..b, I t) →
    ∀ t, 0 < t → v t ≤ max V (κ ^ 2 * t)⁻¹ := by
  dsimp only
  intro hFInt hFlux hIInt hCoarea
  exact actual_green_superlevel_bound_of_slab_inequalities Γ U o u hU hCompact hFinite ho hCont
    hBoundary hPole hHarmonic V κ hV hκ
    (fun D hOpen hConn hComp hPoleD _ => hIso D hOpen hConn hComp hPoleD) hFInt hFlux hIInt
    (fun a b ha hab => (hCoarea a b ha hab).ge)

end WP.V5.Local.ConformalWitness.AnchoredHull
