import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCleanAnnularMeridian
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothFermiGerm

/-! An original periodic closed contour agrees with its transverse
local graph throughout a genuine open meridian chart. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set Topology Schoenflies WP.Topology.PlanarCrosscutClosedCells
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- The original curve has no other branches arbitrarily close to the
chosen transverse point. The exact local graph covers the full trace
in its open chart, preserving the chosen original parameter. -/
theorem original_periodic_contour_local_graph
    (f : ℝ → Plane) (hf : Continuous f) (hp : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1)) (e : Plane ≃ₜ ℝ × ℝ) (x : ℝ) :
    let θ (t : ℝ) := (e (f t)).1
    let ρ (t : ℝ) := (e (f t)).2
    ContDiff ℝ ∞ θ → ContDiff ℝ ∞ ρ → deriv θ x ≠ 0 →
    ∃ (g : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ g ∧ 0 < ε ∧ g (θ x) = ρ x ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Ioo (θ x - ε) (θ x + ε) →
        p.2 - g p.1 ∈ Ioo (-ε) ε → (e.symm p ∈ range f ↔ p.2 = g p.1) := by
  let θ (t : ℝ) := (e (f t)).1
  let ρ (t : ℝ) := (e (f t)).2
  change ContDiff ℝ ∞ θ → ContDiff ℝ ∞ ρ → _
  intro hθ hρ hDer
  obtain ⟨inv,hAt,hLeft,hRight⟩ := exists_smooth_local_inverse_neighborhood
    (Eventually.of_forall fun t => hθ.contDiffAt (x := t)) hDer
  have hgerm : ∀ᶠ s in 𝓝 (θ x), ContDiffAt ℝ ∞ (ρ ∘ inv) s := by
    filter_upwards [hRight] with s hs
    exact hρ.contDiffAt.comp s hs.2
  obtain ⟨g,hg,hAgree⟩ := exists_global_smooth_real_germ hgerm
  have hgAt : g (θ x) = ρ x := by
    have h := hAgree.self_of_nhds
    simpa only [Function.comp_apply,hAt] using h.symm
  have hAngular : ∀ᶠ s in 𝓝 (θ x), θ (inv s) = s ∧ ρ (inv s) = g s := by
    filter_upwards [hRight,hAgree] with s hs he
    exact ⟨hs.1,he⟩
  obtain ⟨δ,hδ,hAngular'⟩ := Metric.mem_nhds_iff.mp hAngular
  obtain ⟨η₀,hη₀,hLeft'⟩ := Metric.mem_nhds_iff.mp hLeft
  let η := min η₀ (1 / 4)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη₀' : η ≤ η₀ := min_le_left _ _
  let A := Icc (x - 1 / 2) (x + 1 / 2)
  let D := A \ Ioo (x-η) (x+η)
  let U := (f '' D)ᶜ
  have hA : f '' A = range f := by
    simpa only [A,show x - 1/2 + 1 = x + 1/2 by ring] using
      hp.image_Icc (show (0 : ℝ) < 1 by norm_num) (x - 1/2)
  have hU : IsOpen U := ((isCompact_Icc.diff isOpen_Ioo).image hf).isClosed.isOpen_compl
  have hX : f x ∈ U := by
    rintro ⟨t,⟨ht,hAway⟩,he⟩
    have hd : max t x < min t x + 1 := by
      rcases le_total t x with htX | hxT
      · rw [max_eq_right htX,min_eq_left htX]
        exact lt_of_lt_of_le (by linarith [ht.1]) le_rfl
      · rw [max_eq_left hxT,min_eq_right hxT]
        linarith [ht.2]
    have htEq := original_periodic_curve_injOn_short f hp hSimple hd
      (show t ∈ Icc (min t x) (max t x) from ⟨min_le_left _ _,le_max_left _ _⟩)
      (show x ∈ Icc (min t x) (max t x) from ⟨min_le_right _ _,le_max_right _ _⟩) he
    exact hAway (htEq.symm ▸ ⟨by linarith,by linarith⟩)
  have hTime {y : Plane} (hyU : y ∈ U) (hy : y ∈ range f) :
      ∃ s : ℝ, s ∈ ball x η₀ ∧ f s = y := by
    obtain ⟨s,hs,he⟩ := hA.symm ▸ hy
    have hN : s ∈ Ioo (x-η) (x+η) := by
      by_contra hn
      exact hyU ⟨s,⟨hs,hn⟩,he⟩
    have hsBall : s ∈ ball x η₀ := by
      rw [mem_ball, Real.dist_eq,abs_lt]
      exact ⟨by linarith [hN.1],by linarith [hN.2]⟩
    exact ⟨s,hsBall,he⟩
  let P (p : ℝ × ℝ) := e.symm (p.1,g p.1 + p.2)
  have hP : Continuous P := e.symm.continuous.comp
    (continuous_fst.prodMk ((hg.continuous.comp continuous_fst).add continuous_snd))
  have hV : P ⁻¹' U ∈ 𝓝 ((θ x,0) : ℝ × ℝ) := by
    exact (hU.preimage hP).mem_nhds (show P (θ x,0) ∈ U from by
      change e.symm (θ x,g (θ x) + 0) ∈ U
      rw [add_zero,hgAt]
      change e.symm (e (f x)) ∈ U
      rwa [e.symm_apply_apply])
  obtain ⟨r,hr,hV'⟩ := Metric.mem_nhds_iff.mp hV
  let ε := min r δ
  have hε : 0 < ε := lt_min hr hδ
  have hεr : ε ≤ r := min_le_left _ _
  have hεδ : ε ≤ δ := min_le_right _ _
  refine ⟨g,ε,hg,hε,hgAt,?_⟩
  intro p hp₁ hp₂
  have hNear : (p.1,p.2-g p.1) ∈ ball (θ x,0) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
    exact ⟨(abs_lt.mpr ⟨by linarith [hp₁.1],by linarith [hp₁.2]⟩).trans_le hεr,
      (abs_lt.mpr hp₂).trans_le hεr⟩
  have hY : e.symm p ∈ U := by
    have h := hV' hNear
    change e.symm (p.1,g p.1+(p.2-g p.1)) ∈ U at h
    have hSum : g p.1 + (p.2 - g p.1) = p.2 := by ring
    rw [hSum] at h
    simpa only [Prod.mk.eta] using h
  have hs : p.1 ∈ ball (θ x) δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hp₁.1],by linarith [hp₁.2]⟩
  have hReg := hAngular' hs
  constructor
  · intro hy
    obtain ⟨s,hs',he⟩ := hTime hY hy
    have heP : e (f s) = p := by rw [he,e.apply_symm_apply]
    have he₁ : θ s = p.1 := congrArg Prod.fst heP
    have he₂ : ρ s = p.2 := congrArg Prod.snd heP
    have hInv : inv (θ s) = s := hLeft' hs'
    have hSame : inv p.1 = s := he₁ ▸ hInv
    calc
      p.2 = ρ s := he₂.symm
      _ = ρ (inv p.1) := congrArg ρ hSame.symm
      _ = g p.1 := hReg.2
  · intro hy
    refine ⟨inv p.1,e.injective ?_⟩
    rw [e.apply_symm_apply]
    exact Prod.ext hReg.1 (hReg.2.trans hy.symm)

/-- A transverse encounter with a physical straight meridian enters and
leaves the original regular Jordan disk on opposite local sides. -/
theorem meridian_switches_original_contour_of_regular_transverse_coordinates
    (f q : ℝ → Plane) (hf : Continuous f) (hp : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1)) (hJ : IsJordanCurve (range f))
    (e : Plane ≃ₜ ℝ × ℝ) (s : ℝ) (r : ℝ → ℝ) (hr : Continuous r)
    (hMono : StrictMono r ∨ StrictAnti r) (hQ : ∀ t, e (q t) = (s,r t)) :
    let θ (t : ℝ) := (e (f t)).1
    let ρ (t : ℝ) := (e (f t)).2
    ContDiff ℝ ∞ θ → ContDiff ℝ ∞ ρ →
    (∀ x t, f x = q t → deriv θ x ≠ 0) → MeridianSwitchesOriginalJordan q (range f) := by
  let θ (t : ℝ) := (e (f t)).1
  let ρ (t : ℝ) := (e (f t)).2
  change ContDiff ℝ ∞ θ → ContDiff ℝ ∞ ρ → (∀ x t, f x=q t → deriv θ x≠0) → _
  intro hθ hρ hTrans t ht
  obtain ⟨x,hx⟩ := ht
  have hxE : e (f x) = (s,r t) := (congrArg e hx).trans (hQ t)
  have hxθ : θ x = s := congrArg Prod.fst hxE
  have hxρ : ρ x = r t := congrArg Prod.snd hxE
  obtain ⟨g,ε,hg,hε,hG,hGraph⟩ := original_periodic_contour_local_graph f hf hp hSimple e x
    hθ hρ (hTrans x t hx)
  have hgs : g s = r t := hxθ ▸ hG.trans hxρ
  change ∀ p : ℝ × ℝ, p.1 ∈ Ioo (θ x-ε) (θ x+ε) →
    p.2-g p.1 ∈ Ioo (-ε) ε → (e.symm p∈range f ↔ p.2=g p.1) at hGraph
  rw [hxθ] at hGraph
  let a := s-ε
  let b := s+ε
  let Γ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => (p.1,p.2-g p.1)
      invFun := fun p => (p.1,p.2+g p.1)
      left_inv := fun p => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun p => Prod.ext rfl (add_sub_cancel_right _ _)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hg.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hg.continuous.comp continuous_fst)) }
  let c := e.trans Γ
  let U := c ⁻¹' (Ioo a b ×ˢ Ioo (-ε) ε)
  let A := c ⁻¹' (Ioo a b ×ˢ Ioo (-ε) 0)
  let B := c ⁻¹' (Ioo a b ×ˢ Ioo 0 ε)
  let C := range f
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).preimage c.continuous
  have hPre (l r : ℝ) : IsPreconnected (c ⁻¹' (Ioo a b ×ˢ Ioo l r)) := by
    rw [← c.image_symm]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ c.symm.continuous.continuousOn
  have hTrace (z : Plane) (hz : z ∈ U) : z ∈ C ↔ (c z).2 = 0 := by
    have hh := hGraph (e z) hz.1 hz.2
    rw [e.symm_apply_apply] at hh
    exact hh.trans sub_eq_zero.symm
  have hCover : U ⊆ (A ∪ B) ∪ C := by
    intro z hz
    rcases lt_trichotomy (c z).2 0 with h | h | h
    · exact Or.inl (Or.inl ⟨hz.1,hz.2.1,h⟩)
    · exact Or.inr ((hTrace z hz).mpr h)
    · exact Or.inl (Or.inr ⟨hz.1,h,hz.2.2⟩)
  have hUA : A ⊆ U := fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans hε⟩
  have hUB : B ⊆ U := fun _ hz => ⟨hz.1,(neg_neg_of_pos hε).trans hz.2.1,hz.2.2⟩
  have hAC : Disjoint A C := disjoint_left.mpr (fun z hz hC => hz.2.2.ne ((hTrace z (hUA hz)).mp hC))
  have hBC : Disjoint B C := disjoint_left.mpr (fun z hz hC => hz.2.1.ne ((hTrace z (hUB hz)).mp hC).symm)
  have hSep := jordan_curve_theorem hJ
  have choose {S : Set Plane} (hS : IsPreconnected S) (hs : Disjoint S C) :
      S ⊆ inside C ∨ S ⊆ outside C := by
    apply hS.subset_or_subset hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside
    rw [inside_union_outside]
    exact disjoint_left.mp hs
  have hcQ (w : ℝ) : c (q w) = (s,r w-r t) := by
    change Γ (e (q w)) = _
    rw [hQ w]
    change (s,r w -g s) = _
    rw [hgs]
  have hS : s ∈ Ioo a b := ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩
  have htU : q t ∈ U := by
    change c (q t) ∈ Ioo a b ×ˢ Ioo (-ε) ε
    rw [hcQ,sub_self]
    exact ⟨hS,neg_neg_of_pos hε,hε⟩
  have htC : q t ∈ C := ⟨x,hx⟩
  have htI : q t ∈ closure (inside C) := frontier_subset_closure (hSep.frontier_inside.symm ▸ htC)
  have htO : q t ∈ closure (outside C) := frontier_subset_closure (hSep.frontier_outside.symm ▸ htC)
  have hOpp : (A ⊆ inside C ∧ B ⊆ outside C) ∨ (B ⊆ inside C ∧ A ⊆ outside C) := by
    rcases choose (hPre (-ε) 0) hAC with hAi | hAo <;> rcases choose (hPre 0 ε) hBC with hBi | hBo
    · obtain ⟨z,hz,ho⟩ := mem_closure_iff.mp htO U hU htU
      rcases hCover hz with (ha | hb) | hc
      · exact False.elim (disjoint_left.mp disjoint_inside_outside (hAi ha) ho)
      · exact False.elim (disjoint_left.mp disjoint_inside_outside (hBi hb) ho)
      · exact False.elim (outside_subset_compl ho hc)
    · exact Or.inl ⟨hAi,hBo⟩
    · exact Or.inr ⟨hBi,hAo⟩
    · obtain ⟨z,hz,hi⟩ := mem_closure_iff.mp htI U hU htU
      rcases hCover hz with (ha | hb) | hc
      · exact False.elim (disjoint_left.mp disjoint_inside_outside hi (hAo ha))
      · exact False.elim (disjoint_left.mp disjoint_inside_outside hi (hBo hb))
      · exact False.elim (inside_subset_compl hi hc)
  have hOut : outside C ⊆ (closedRegion C)ᶜ := by
    intro z hz hn
    rcases hn with hc | hi
    · exact outside_subset_compl hz hc
    · exact disjoint_left.mp disjoint_inside_outside hi hz
  have hNear : ∀ᶠ w in 𝓝 t, r w - r t ∈ Ioo (-ε) ε := by
    exact ((hr.sub continuous_const).continuousAt (x := t)).eventually
      (isOpen_Ioo.mem_nhds (show r t-r t ∈ Ioo (-ε) ε by rw [sub_self]; exact ⟨neg_neg_of_pos hε,hε⟩))
  obtain ⟨η,hη,hNear'⟩ := Metric.mem_nhds_iff.mp hNear
  have hNearI {w : ℝ} (hw : w ∈ Ioo (t-η) (t+η)) : r w-r t ∈ Ioo (-ε) ε := by
    apply hNear'
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hSides : (MapsTo q (Ioo (t-η) t) A ∧ MapsTo q (Ioo t (t+η)) B) ∨
      (MapsTo q (Ioo t (t+η)) A ∧ MapsTo q (Ioo (t-η) t) B) := by
    rcases hMono with h | h
    · refine Or.inl ⟨?_,?_⟩
      · intro w hw
        change c (q w) ∈ Ioo a b ×ˢ Ioo (-ε) 0
        rw [hcQ]
        exact ⟨hS,(hNearI ⟨hw.1,by linarith [hw.2]⟩).1,sub_neg.mpr (h hw.2)⟩
      · intro w hw
        change c (q w) ∈ Ioo a b ×ˢ Ioo 0 ε
        rw [hcQ]
        exact ⟨hS,sub_pos.mpr (h hw.1),(hNearI ⟨by linarith [hw.1],hw.2⟩).2⟩
    · refine Or.inr ⟨?_,?_⟩
      · intro w hw
        change c (q w) ∈ Ioo a b ×ˢ Ioo (-ε) 0
        rw [hcQ]
        exact ⟨hS,(hNearI ⟨by linarith [hw.1],hw.2⟩).1,sub_neg.mpr (h hw.1)⟩
      · intro w hw
        change c (q w) ∈ Ioo a b ×ˢ Ioo 0 ε
        rw [hcQ]
        exact ⟨hS,sub_pos.mpr (h hw.2),(hNearI ⟨hw.1,by linarith [hw.2]⟩).2⟩
  refine ⟨η,hη,?_⟩
  rcases hOpp with h | h <;> rcases hSides with hu | hu
  · exact Or.inl ⟨hu.1.mono_right h.1,hu.2.mono_right (h.2.trans hOut)⟩
  · exact Or.inr ⟨hu.1.mono_right h.1,hu.2.mono_right (h.2.trans hOut)⟩
  · exact Or.inr ⟨hu.2.mono_right h.1,hu.1.mono_right (h.2.trans hOut)⟩
  · exact Or.inl ⟨hu.2.mono_right h.1,hu.1.mono_right (h.2.trans hOut)⟩

/-- In polar coordinates for the original carrier, regularity of the
original angular lift at the chosen ray supplies the actual local side
change. Encounters with the opposite ray impose no extra hypothesis. -/
theorem meridian_switches_original_polar_contour
    (f q : ℝ → Plane) (hf : Continuous f) (hp : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1)) (hJ : IsJordanCurve (range f))
    (e : Plane ≃ₜ ℝ × ℝ) (ρ θ r : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hθ : ContDiff ℝ ∞ θ)
    (hr : Continuous r) (hMono : StrictMono r ∨ StrictAnti r)
    (hF : ∀ t, e (f t) = (Real.exp (ρ t) * Real.sin (θ t),Real.exp (ρ t) * Real.cos (θ t)))
    (hQ : ∀ t, e (q t) = (0,Real.exp (r t)))
    (hTrans : ∀ t, Real.sin (θ t) = 0 → 0 < Real.cos (θ t) → deriv θ t ≠ 0) :
    MeridianSwitchesOriginalJordan q (range f) := by
  let v (t : ℝ) := Real.exp (r t)
  have hv : Continuous v := Real.continuous_exp.comp hr
  have hMono' : StrictMono v ∨ StrictAnti v :=
    hMono.imp (fun h _ _ hXY => Real.exp_lt_exp.mpr (h hXY))
      (fun h _ _ hXY => Real.exp_lt_exp.mpr (h hXY))
  have hFirst : (fun t => (e (f t)).1) = fun t => Real.exp (ρ t) * Real.sin (θ t) := by
    funext t
    rw [hF]
  have hSecond : (fun t => (e (f t)).2) = fun t => Real.exp (ρ t) * Real.cos (θ t) := by
    funext t
    rw [hF]
  have hE : ContDiff ℝ ∞ (fun t => Real.exp (ρ t)) := Real.contDiff_exp.comp hρ
  have hFirstSmooth : ContDiff ℝ ∞ (fun t => (e (f t)).1) := by
    rw [hFirst]
    exact hE.mul (Real.contDiff_sin.comp hθ)
  have hSecondSmooth : ContDiff ℝ ∞ (fun t => (e (f t)).2) := by
    rw [hSecond]
    exact hE.mul (Real.contDiff_cos.comp hθ)
  refine meridian_switches_original_contour_of_regular_transverse_coordinates f q hf hp hSimple hJ e 0 v hv
    hMono' hQ hFirstSmooth hSecondSmooth ?_
  intro x t hx
  have he := (congrArg e hx).trans (hQ t)
  rw [hF] at he
  have hs₀ : Real.exp (ρ x) * Real.sin (θ x) = 0 := congrArg Prod.fst he
  have hs : Real.sin (θ x) = 0 := (mul_eq_zero.mp hs₀).resolve_left (Real.exp_pos _).ne'
  have hc₀ : Real.exp (ρ x) * Real.cos (θ x) = Real.exp (r t) := congrArg Prod.snd he
  have hc : 0 < Real.cos (θ x) := (mul_pos_iff_of_pos_left (Real.exp_pos (ρ x))).mp (hc₀.symm ▸ Real.exp_pos _)
  have hDρ := (Real.hasDerivAt_exp (ρ x)).comp x ((hρ.differentiable (by simp) x).hasDerivAt)
  have hDθ := (Real.hasDerivAt_sin (θ x)).comp x ((hθ.differentiable (by simp) x).hasDerivAt)
  rw [hFirst]
  change deriv ((Real.exp ∘ ρ) * (Real.sin ∘ θ)) x ≠ 0
  rw [(hDρ.mul hDθ).deriv]
  simpa only [Function.comp_apply,hs,mul_zero,zero_add] using
    mul_ne_zero (Real.exp_pos (ρ x)).ne' (mul_ne_zero hc.ne' (hTrans x hs hc))


end WP.Spectral.RelativeGeodesic
