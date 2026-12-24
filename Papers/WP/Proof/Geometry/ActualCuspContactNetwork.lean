import Papers.WP.Proof.Geometry.ActualCuspContactConnector
import Papers.WP.Proof.Geometry.ActualCuspHorizontalChord
import Papers.WP.Proof.Geometry.ActualCollaredThreeCuspEdges

/-! The original first cusp contact produces a collared geodesic network
of two genuine cusp chords and one original exterior connector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicModel.Axial.AxisClassification HyperbolicMargulis
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.SupportRelativeCandidate

/-- The unit cusp projection has no distinct lifts less than one original
horizontal period apart, whenever its literal high-band fibers are used. -/
private theorem cusp_lifts_eq_of_horizontal_gap {z w : ℍ}
    (h : ∃ n : ℤ, w = (n : ℝ) +ᵥ z) (hGap : |w.re - z.re| < 1) : z = w := by
  obtain ⟨n,hn⟩ := h
  have hIm : w.im = z.im := by rw [hn,UpperHalfPlane.vadd_im]
  have hRe : w.re = (n : ℝ) + z.re := by rw [hn,UpperHalfPlane.vadd_re]
  have hLn : (-1 : ℤ) < n := by
    exact_mod_cast (show (-1 : ℝ) < n by linarith only [(abs_lt.mp hGap).1,hRe])
  have hUn : n < (1 : ℤ) := by
    exact_mod_cast (show (n : ℝ) < 1 by linarith only [(abs_lt.mp hGap).2,hRe])
  have h₀ : n = 0 := by omega
  exact UpperHalfPlane.ext_re_im (by simpa [h₀] using hRe.symm) hIm.symm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1500000 in
-- The same three exact edges carry distinct physical endpoint and lift data.
/-- The first-contact network uses two original cusp chords and one
exterior geodesic. Their lengths sum to at most actual area plus one. -/
theorem exists_actual_cusp_contact_network
    (P : Γ) (hP : P ∈ primitiveParabolics Γ)
    (hUnit : (P : SL(2, ℝ)) = unipotent 1 ∨ (P : SL(2, ℝ)) = -unipotent 1)
    (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ (η : Γ) (a : Fin 3 → ℝ → ℍ) (L : Fin 3 → ℝ)
      (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N),
      ¬ Commute P η ∧ (∀ i, Isometry (a i)) ∧ (∀ i, 0 < L i) ∧
      a 0 (L 0) = a 1 0 ∧ a 1 (L 1) = P • a 0 0 ∧
      a 0 (L 0) = η • a 2 0 ∧ a 2 (L 2) = a 0 0 ∧
      OrbitSurface.projection Γ (a 0 0) ≠ OrbitSurface.projection Γ (a 1 0) ∧
      N.support = ⋃ i, (OrbitSurface.projection Γ ∘ a i) '' Icc 0 (L i) ∧
      NeighborhoodSpineCollars D ∧
      Nonempty (RecordedThreeEdges N (fun _ => 0) L (fun i => OrbitSurface.projection Γ ∘ a i)) ∧
      (∑ i, L i) ≤ (OrbitSurface.area Γ univ).toReal+1 := by
  obtain ⟨M,h,r,c,hh,hr,hSmall,hWidth,hc,hGeo,hcInj,hStart,hEnd,hFib,hAway⟩ :=
    exists_actual_shrunk_cusp_contact_normal Γ P hP hUnit hf
  let z := c (2*r)
  let w := (M : SL(2, ℝ))⁻¹ • c 0
  let x := z.re
  obtain ⟨n,hn⟩ := exists_integer_horizontal_reduce 1 (w.re-x) (by norm_num)
  let η := P^n * M⁻¹
  let v := η • c 0
  let y := v.re
  have hUnit' : inFrame (1 : SL(2, ℝ)) P = unipotent 1 ∨
      inFrame (1 : SL(2, ℝ)) P = -unipotent 1 := by simpa [inFrame] using hUnit
  have hv : v = (n : ℝ) +ᵥ w := by
    change (((P : SL(2, ℝ))^n) * (M : SL(2, ℝ))⁻¹) • c 0 = _
    rw [mul_smul]
    simpa only [one_smul,mul_one] using framed_parabolic_zpow (1 : SL(2, ℝ)) P 1 hUnit' n w
  have hvH : v.im = h := by rw [hv,UpperHalfPlane.vadd_im]; exact hStart
  have hvR : y = (n : ℝ) + w.re := by rw [show y = v.re from rfl,hv,UpperHalfPlane.vadd_re]
  have hXY : OrbitSurface.projection Γ z ≠ OrbitSurface.projection Γ v := by
    intro he
    have hEq : OrbitSurface.projection Γ (c 0) = OrbitSurface.projection Γ (c (2*r)) :=
      (OrbitSurface.projection_smul Γ η (c 0)).symm.trans he.symm
    have h₂ : 0 < 2*r := by positivity
    exact h₂.ne' (hcInj ⟨le_rfl,h₂.le⟩ ⟨h₂.le,le_rfl⟩ hEq).symm
  have hy₀ : x ≤ y := by
    have h := hn.1
    rw [mul_one] at h
    linarith only [h,hvR]
  have hy₁ : y < x+1 := by
    have h := hn.2
    rw [abs_one,mul_one] at h
    linarith only [h,hvR]
  have hxy : x < y := lt_of_le_of_ne hy₀ (fun he =>
    hXY (congrArg (OrbitSurface.projection Γ) (UpperHalfPlane.ext_re_im he (hEnd.trans hvH.symm))))
  have hz : z = cuspNormalPoint x h hh := UpperHalfPlane.ext_re_im rfl hEnd
  have hw : v = cuspNormalPoint y h hh := UpperHalfPlane.ext_re_im rfl hvH
  have hPz : P • z = cuspNormalPoint (x+1) h hh := by
    change (P : SL(2, ℝ)) • z = _
    rw [signed_unipotent_action _ _ hUnit]
    apply UpperHalfPlane.ext_re_im
    · rw [UpperHalfPlane.vadd_re]
      exact add_comm _ _
    · rw [UpperHalfPlane.vadd_im]
      exact hEnd
  obtain ⟨a₀,L₀,hIso₀,hL₀,hLen₀,ha₀,ha₁,hMono₀,hH₀⟩ :=
    exists_actual_horizontal_cusp_chord x y h hxy hh
  obtain ⟨a₁,L₁,hIso₁,hL₁,hLen₁,ha'₀,ha'₁,hMono₁,hH₁⟩ :=
    exists_actual_horizontal_cusp_chord y (x+1) h hy₁ hh
  have h₀ : a₀ 0 = z := ha₀.trans hz.symm
  have h₁ : a₀ L₀ = v := ha₁.trans hw.symm
  have h₂ : a₁ 0 = v := ha'₀.trans hw.symm
  have h₃ : a₁ L₁ = P • z := ha'₁.trans hPz.symm
  let a := ![a₀,a₁,c]
  let L := ![L₀,L₁,2*r]
  let π := OrbitSurface.projection Γ
  have hIs (i : Fin 3) : Isometry (a i) := by
    fin_cases i <;> first | exact hIso₀ | exact hIso₁ | exact hGeo
  have hL (i : Fin 3) : 0 < L i := by
    fin_cases i <;> first | exact hL₀ | exact hL₁ | exact mul_pos (by norm_num) hr
  have hBand₀ (u : ℝ) (hu : u ∈ Icc 0 L₀) : (a₀ u).re ∈ Icc x y := by
    exact ⟨by simpa [h₀,x] using hMono₀.monotone hu.1,by simpa [h₁,y] using hMono₀.monotone hu.2⟩
  have hBand₁ (u : ℝ) (hu : u ∈ Icc 0 L₁) : (a₁ u).re ∈ Icc y (x+1) := by
    exact ⟨by simpa [h₂,y] using hMono₁.monotone hu.1,
      by simpa [ha'₁,cuspNormalPoint] using hMono₁.monotone hu.2⟩
  have hi₀ : InjOn (π ∘ a₀) (Icc 0 L₀) := by
    intro s hs t ht he
    have hH := (hFib _ _ (hH₀ s hs) (hH₀ t ht)).mp he
    apply hIso₀.injective
    apply cusp_lifts_eq_of_horizontal_gap hH
    have hS := hBand₀ s hs
    have hT := hBand₀ t ht
    exact abs_lt.mpr ⟨by linarith only [hS.2,hT.1,hy₁],by linarith only [hT.2,hS.1,hy₁]⟩
  have hi₁ : InjOn (π ∘ a₁) (Icc 0 L₁) := by
    intro s hs t ht he
    have hH := (hFib _ _ (hH₁ s hs) (hH₁ t ht)).mp he
    apply hIso₁.injective
    apply cusp_lifts_eq_of_horizontal_gap hH
    have hS := hBand₁ s hs
    have hT := hBand₁ t ht
    exact abs_lt.mpr ⟨by linarith only [hS.2,hT.1,hxy],by linarith only [hT.2,hS.1,hxy]⟩
  have hi (i : Fin 3) : InjOn (π ∘ a i) (Icc 0 (L i)) := by
    fin_cases i <;> first | exact hi₀ | exact hi₁ | exact hcInj
  have hd₀₁ : Disjoint ((π ∘ a₀) '' Ioo 0 L₀) ((π ∘ a₁) '' Ioo 0 L₁) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have hP₀ : (a₀ s).re ∈ Ioo x y := by
      exact ⟨by simpa [h₀,x] using hMono₀ hs.1,by simpa [h₁,y] using hMono₀ hs.2⟩
    have hP₁ : (a₁ t).re ∈ Ioo y (x+1) := by
      exact ⟨by simpa [h₂,y] using hMono₁ ht.1,
        by simpa [ha'₁,cuspNormalPoint] using hMono₁ ht.2⟩
    have hH := (hFib _ _ (hH₀ s ⟨hs.1.le,hs.2.le⟩) (hH₁ t ⟨ht.1.le,ht.2.le⟩)).mp he.symm
    have hGap : |(a₁ t).re-(a₀ s).re| < 1 := abs_lt.mpr
      ⟨by linarith only [hP₀.2,hP₁.1],by linarith only [hP₀.1,hP₁.2]⟩
    exact (hP₀.2.trans hP₁.1).ne
      (congrArg UpperHalfPlane.re (cusp_lifts_eq_of_horizontal_gap hH hGap))
  have hdC (b : ℝ → ℍ) (B : ℝ) (hB : ∀ t ∈ Icc 0 B, h ≤ (b t).im) :
      Disjoint ((π ∘ b) '' Ioo 0 B) ((π ∘ c) '' Ioo 0 (2*r)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    apply hAway t ht
    exact ⟨b s,hB s ⟨hs.1.le,hs.2.le⟩,he.symm⟩
  have hd (i j : Fin 3) (hij : i ≠ j) :
      Disjoint ((π ∘ a i) '' Ioo 0 (L i)) ((π ∘ a j) '' Ioo 0 (L j)) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hd₀₁ | exact hd₀₁.symm |
        exact hdC a₀ L₀ hH₀ | exact (hdC a₀ L₀ hH₀).symm |
        exact hdC a₁ L₁ hH₁ | exact (hdC a₁ L₁ hH₁).symm
  have hStart (i : Fin 3) : π (a i 0) = (![π z,π v,π v] : Fin 3 → OrbitSurface Γ) i := by
    fin_cases i
    · exact congrArg π h₀
    · exact congrArg π h₂
    · exact (OrbitSurface.projection_smul Γ η (c 0)).symm
  have hEnd (i : Fin 3) : π (a i (L i)) = (![π v,π z,π z] : Fin 3 → OrbitSurface Γ) i := by
    fin_cases i
    · exact congrArg π h₁
    · exact (congrArg π h₃).trans (OrbitSurface.projection_smul Γ P z)
    · rfl
  have hComm : ¬ Commute P η := by
    intro h
    have hp := ((Commute.refl P).zpow_right n).inv_right.mul_right h
    have he : (P^n)⁻¹ * η = M⁻¹ := by dsimp [η]; group
    rw [he] at hp
    have hp' : Commute P M := by simpa only [inv_inv] using hp.inv_right
    obtain ⟨d,hd | hd⟩ := signed_unipotent_of_commute_signed P M 1 (by norm_num)
      hUnit (hp'.map Γ.subtype)
    · exact hc (by rw [hd]; norm_num [unipotent])
    · exact hc (by rw [hd]; norm_num [unipotent])
  obtain ⟨N,D,hN,hColl,_,_,hRec⟩ :=
    collared_three_cusp_edges Γ a L hL hIs (π z) (π v) hXY hStart hEnd hi hd
  have hNe : π (a 0 0) ≠ π (a 1 0) := by
    change π (a₀ 0) ≠ π (a₁ 0)
    rw [h₀,h₂]
    exact hXY
  refine ⟨η,a,L,N,D,hComm,hIs,hL,h₁.trans h₂.symm,h₃.trans (congrArg (P • ·) h₀.symm),
    h₁,rfl.trans h₀.symm,hNe,hN,hColl,hRec,?_⟩
  rw [Fin.sum_univ_three]
  have hSum : L₀ + L₁ ≤ 1/h := by
    have he : (y-x)/h + (x+1-y)/h = 1/h := by rw [← add_div]; ring_nf
    exact (add_le_add hLen₀ hLen₁).trans_eq he
  exact add_le_add (hSum.trans hWidth) hSmall

end WP.Geometry.HyperbolicCusps
