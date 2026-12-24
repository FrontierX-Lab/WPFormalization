import Papers.WP.Proof.Geometry.CuspOpeningRetainedWedge
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The portion of the actual boundary axis between the curved and
vertical ribs is a full period of the opened geodesic. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

private theorem opening_axis_real_injective {d : ℝ} (hd : 0 < d) :
    Function.Injective (fun t => (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd) t).re) := by
  let a := hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)
  intro s t he
  apply (isometry_hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)).injective
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact he
  · have hs := (openingMatrix_axis_iff hd (a s)).mp (mem_range_self s)
    have ht := (openingMatrix_axis_iff hd (a t)).mp (mem_range_self t)
    change (a s).re = (a t).re at he
    rw [he] at hs
    exact (sq_eq_sq₀ (a s).im_pos.le (a t).im_pos.le).mp (by linarith only [hs,ht])

private theorem opening_axis_left_rib_maps_to_right {d : ℝ} (hd : 0 < d)
    (h1 : d ≤ 1) (hDR : d*openingAxisRadius d ≤ 1/4) :
    let z := openingRailPoint (-1/(1+d)) (openingRibHeight d) (openingRibHeight_pos hd)
    z ∈ range (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)) ∧
      (openingMatrix d • z).re = 1 := by
  let y := openingRibHeight d
  let z := openingRailPoint (-1/(1+d)) y (openingRibHeight_pos hd)
  have hz := ((opening_axis_curved_rib hd z).mpr ⟨rfl,rfl⟩).1
  have hC := (openingMatrix_axis_iff hd z).mp hz
  have hyR : y ≤ openingAxisRadius d := (sq_le_sq₀ (openingRibHeight_pos hd).le
    (openingAxisRadius_pos hd).le).mp (by
      change z.im^2 ≤ _
      linarith only [hC,sq_nonneg (z.re-1/2)])
  have hdy : d*y ≤ 1/4 := (mul_le_mul_of_nonneg_left hyR hd.le).trans hDR
  refine ⟨hz,?_⟩
  have he : ((z:ℍ):ℂ) = -((wedgeWidth d y:ℝ):ℂ)+(y:ℂ)*Complex.I := by
    rw [opening_wedge_width_at_curved_rib hd h1]
    apply Complex.ext
    · change -(1:ℝ)/(1+d) = _
      simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
        mul_zero,Complex.ofReal_im,Complex.I_im,zero_sub]
      ring
    · simp [z,openingRailPoint]
  change ((openingMatrix d • z : ℍ) : ℂ).re = 1
  rw [openingMatrix_smul_coe,he,openingMobius_seam hd (openingRibHeight_pos hd).le hdy]
  simp

/-- The cropped segment projects onto the literal full native boundary
geodesic, since its two rib intersections differ by one actual deck
translation. No comparison with an abstract metric circle is used. -/
theorem opening_axis_cropped_segment_projects_full_of_period (Γ : Subgroup SL(2,ℝ))
    {d : ℝ} (hd : 0 < d) (h1 : d ≤ 1) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hΓ : ∀ z : ℍ, OrbitSurface.projection Γ (openingMatrix d • z) =
      OrbitSurface.projection Γ z) :
    let a := hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)
    OrbitSurface.projection Γ '' (range a ∩ {z | z.re ∈ Icc (-1/(1+d)) 1}) =
      OrbitSurface.projection Γ '' range a := by
  let A := openingMatrix d
  let a := hyperbolicAxis A (openingMatrix_hyperbolic hd)
  let ℓ := translationLength A
  let y := openingRibHeight d
  let z := openingRailPoint (-1/(1+d)) y (openingRibHeight_pos hd)
  have hℓ : 0 < ℓ := by
    change 0 < translationLength A
    rw [translationLength_eq_traceLength A (openingMatrix_hyperbolic hd)]
    exact traceLength_pos A (openingMatrix_hyperbolic hd)
  obtain ⟨hz,hRight⟩ := opening_axis_left_rib_maps_to_right hd h1 hDR
  obtain ⟨t₀,ht₀⟩ : z ∈ range a := hz
  have hStep (t : ℝ) : A • a t = a (t+ℓ) :=
    hyperbolicAxis_translates A (openingMatrix_hyperbolic hd) t
  have hStart : (a t₀).re = -1/(1+d) := by rw [ht₀]; rfl
  have hEnd : (a (t₀+ℓ)).re = 1 := by rw [←hStep,ht₀]; exact hRight
  have hCont : Continuous (fun t => (a t).re) := UpperHalfPlane.continuous_re.comp
    (isometry_hyperbolicAxis A (openingMatrix_hyperbolic hd)).continuous
  have hX : StrictMono (fun t => (a t).re) := by
    rcases hCont.strictMono_of_inj (opening_axis_real_injective hd) with h|h
    · exact h
    · have hLt : t₀ < t₀+ℓ := lt_add_of_pos_right _ hℓ
      have hi := h hLt
      change (a (t₀+ℓ)).re < (a t₀).re at hi
      rw [hEnd,hStart] at hi
      have hn : (-1/(1+d):ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      linarith
  have hPeriod : Function.Periodic (OrbitSurface.projection Γ ∘ a) ℓ := by
    intro t
    change OrbitSurface.projection Γ (a (t+ℓ)) = OrbitSurface.projection Γ (a t)
    rw [←hStep]
    exact hΓ (a t)
  apply subset_antisymm (image_mono inter_subset_left)
  rintro _ ⟨w,⟨t,rfl⟩,rfl⟩
  let k : ℤ := ⌊(t-t₀)/ℓ⌋
  let r := t₀+ℓ*Int.fract ((t-t₀)/ℓ)
  have hr₀ : t₀ ≤ r := le_add_of_nonneg_right (mul_nonneg hℓ.le (Int.fract_nonneg _))
  have hr₁ : r < t₀+ℓ := by
    change t₀+ℓ*Int.fract ((t-t₀)/ℓ) < t₀+ℓ
    have h := mul_lt_mul_of_pos_left (Int.fract_lt_one ((t-t₀)/ℓ)) hℓ
    linarith only [h]
  have ht : t = r+(k:ℝ)*ℓ := by
    dsimp only [r,k,Int.fract]
    field_simp [hℓ.ne']
    ring
  have hproj : OrbitSurface.projection Γ (a r) = OrbitSurface.projection Γ (a t) := by
    calc
      _ = OrbitSurface.projection Γ (a (r+(k:ℝ)*ℓ)) := ((hPeriod.int_mul k) r).symm
      _ = _ := congrArg (OrbitSurface.projection Γ ∘ a) ht.symm
  have hLower := hX.monotone hr₀
  have hUpper := hX.monotone hr₁.le
  change (a t₀).re ≤ (a r).re at hLower
  change (a r).re ≤ (a (t₀+ℓ)).re at hUpper
  rw [hStart] at hLower
  rw [hEnd] at hUpper
  exact ⟨a r,⟨mem_range_self r,hLower,hUpper⟩,hproj⟩

theorem opening_axis_cropped_segment_projects_full (Γ : Subgroup SL(2,ℝ))
    {d : ℝ} (hd : 0 < d) (h1 : d ≤ 1) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hΓ : openingMatrix d ∈ Γ) :
    let a := hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)
    OrbitSurface.projection Γ '' (range a ∩ {z | z.re ∈ Icc (-1/(1+d)) 1}) =
      OrbitSurface.projection Γ '' range a :=
  opening_axis_cropped_segment_projects_full_of_period Γ hd h1 hDR
    (fun z => OrbitSurface.projection_smul Γ ⟨openingMatrix d,hΓ⟩ z)

/-- The complete actual boundary curve has normalized representatives
in the open height region where the prescribed cutoff is one. -/
theorem opening_full_axis_projects_inside_high_neighborhood (Γ : Subgroup SL(2,ℝ))
    {d Y : ℝ} (hd : 0 < d) (h1 : d ≤ 1) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hΓ : openingMatrix d ∈ Γ) (hY : Y < openingRibHeight d) :
    OrbitSurface.projection Γ '' range (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)) ⊆
      OrbitSurface.projection Γ '' {z | Y < z.im} := by
  rw [←opening_axis_cropped_segment_projects_full Γ hd h1 hDR hΓ]
  apply image_mono
  intro z hz
  exact hY.trans_le (opening_axis_segment_above_rib hd z hz.1 hz.2)

open WP.V5.Local WP.V5.Local.Representation in
/-- The boundary period belongs to the reconstructed PSL group. On any
coherent SL lift of that same group the entire axis trace lies in the
image of the height plateau, even when the deck generator lifts negatively. -/
theorem opening_full_axis_projects_inside_high_neighborhood_of_lift
    (Δ : Subgroup PSL2) (l : SL2Lift Δ)
    {d Y : ℝ} (hd : 0 < d) (h1 : d ≤ 1) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hΔ : (QuotientGroup.mk (openingMatrix d) : PSL2) ∈ Δ) (hY : Y < openingRibHeight d) :
    OrbitSurface.projection l.group '' range (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)) ⊆
      OrbitSurface.projection l.group '' {z | Y < z.im} := by
  let a := l.equivalence.symm ⟨QuotientGroup.mk (openingMatrix d), hΔ⟩
  have ha : (QuotientGroup.mk (a : SL(2,ℝ)) : PSL2) =
      (QuotientGroup.mk (openingMatrix d) : PSL2) :=
    (l.projects a).trans (congrArg Subtype.val (l.equivalence.apply_symm_apply _))
  have hPeriod (z : ℍ) : OrbitSurface.projection l.group (openingMatrix d • z) =
      OrbitSurface.projection l.group z := by
    have hAction : (a : SL(2,ℝ)) • z = openingMatrix d • z :=
      congrArg (fun g : PSL2 => g • z) ha
    rw [←hAction]
    exact OrbitSurface.projection_smul l.group a z
  rw [←opening_axis_cropped_segment_projects_full_of_period l.group hd h1 hDR hPeriod]
  exact image_mono fun z hz => hY.trans_le (opening_axis_segment_above_rib hd z hz.1 hz.2)

end WP.V5.CuspOpening
