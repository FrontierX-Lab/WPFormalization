import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspSingleSeamSegment
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalPeriodicCutPair

/-! The compact original seam track and the local original contour have
one larger physical sheet. Its smaller support avoids all other written
old contour parameters. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem periodic_single_contact_integer_times {X : Type*} (f : ℝ → X)
    (hPer : Periodic f 1) (S : Set X) (t₀ : ℝ)
    (hOnly : Ico (0 : ℝ) 1 ∩ f ⁻¹' S = {t₀}) (t : ℝ) (ht : f t ∈ S) :
    ∃ n : ℤ, t = t₀ + (n : ℝ) := by
  have hEq : f (Int.fract t) = f t := by simpa only [Int.fract,mul_one] using hPer.sub_int_mul_eq (⌊t⌋) (x := t)
  have hEvent : Int.fract t ∈ Ico (0 : ℝ) 1 ∩ f ⁻¹' S :=
    ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,(show f (Int.fract t) ∈ S from hEq.symm ▸ ht)⟩
  have hTime : Int.fract t = t₀ := mem_singleton_iff.mp (hOnly ▸ hEvent)
  exact ⟨⌊t⌋,by rw [←hTime,Int.fract]; ring⟩

/-- The actual original single-seam radial track admits compactly
contained support disjoint from the complementary written old times. -/
theorem exists_actual_cusp_single_seam_inner_support {ι : Type*} [Finite ι]
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (γ : Γ) (P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ.val = unipotent L ∨ inFrame P γ.val = -unipotent L) (flip : Bool) (s R : ℝ)
    (q : ℝ → ℍ) (hq : Continuous q) (hDeck : ∀ t, q (t+1) = γ • q t)
    (hSimple : InjOn (OrbitSurface.projection Γ ∘ q) (Ico (0 : ℝ) 1))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (t₀ : ℝ) (n : ℤ) {α β : ℝ}
    (hα : α < t₀) (hβ : t₀ < β) (hShort : β < α+1) :
    let π := OrbitSurface.projection Γ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_cusp_jordan_rendering γ.val P L hL hForm flip
    let fR (t : ℝ) := (e (πK (q t))).val
    let B := (fun x : OrbitSurface K => (e x).val) ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
    let ray (r : ℝ) := πK (originalCuspChartPoint P flip r s)
    let S := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    let d := originalCuspSecantChart P flip
    let θ := (d (q t₀)).re
    let ρ := (d (q t₀)).im
    let rail (r : ℝ) := originalCuspChartPoint P flip r θ
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      B ⊆ V → (∀ i, Disjoint (fixed i).trace (p '' B)) →
      IsJordanCurve (range fR) → (0 : Plane) ∈ inside (range fR) → (∀ t, Real.exp R < ‖fR t‖) →
      S = {t₀} → θ = s+(n : ℝ)*L →
      ∃ U W : Set ℍ, IsOpen U ∧ IsOpen W ∧ W ⊆ U ∧ InjOn π U ∧
        π '' U ⊆ interior (imageDomain Γ C) ∧ πK '' U ⊆ V ∧ q '' Icc α β ⊆ U ∧
        R < ρ ∧ rail '' Icc R ρ ⊆ W ∧
        (∀ i, Disjoint (fixed i).trace (π '' U)) ∧
        Disjoint ((π ∘ q) '' Icc β (α+1)) (π '' W) := by
  let π := OrbitSurface.projection Γ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  let e := original_cusp_jordan_rendering γ.val P L hL hForm flip
  let c (x : OrbitSurface K) := (e x).val
  let fR (t : ℝ) := c (πK (q t))
  let B := c ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
  let ray (r : ℝ) := πK (originalCuspChartPoint P flip r s)
  let d := originalCuspSecantChart P flip
  let θ := (d (q t₀)).re
  let ρ := (d (q t₀)).im
  let rail (r : ℝ) := originalCuspChartPoint P flip r θ
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hIV hVInside hBV hProtect hJ hOrigin hOuter hOnly hAngle
  obtain ⟨hRρ,hPoint,hSameRay,hRailB⟩ := actual_original_cusp_closed_single_seam_segment
    γ.val P L hL hForm flip s R q hDeck t₀ n hJ hOrigin hOuter hOnly hAngle
  have hP (x : ℍ) : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ hK x
  let b : K := ⟨γ,Subgroup.mem_zpowers _⟩
  have hQPer : Periodic (πK ∘ q) 1 := by
    intro t
    change πK (q (t+1)) = πK (q t)
    rw [hDeck]
    exact OrbitSurface.projection_smul K b (q t)
  have hOnlyAt (t : ℝ) (hlo : t₀-1 < t) (hhi : t < t₀+1) (ht : πK (q t) ∈ range ray) : t = t₀ := by
    obtain ⟨j,hj⟩ := periodic_single_contact_integer_times (πK ∘ q) hQPer (range ray) t₀ hOnly t ht
    have hlo' : (-1 : ℝ) < (j : ℝ) := by linarith only [hlo,hj]
    have hhi' : (j : ℝ) < 1 := by linarith only [hhi,hj]
    have h₀ : (-1 : ℤ) < j := by exact_mod_cast hlo'
    have h₁ : j < (1 : ℤ) := by exact_mod_cast hhi'
    have hZero : j = 0 := by omega
    simpa only [hZero,Int.cast_zero,add_zero] using hj
  have hRayInj : Injective ray := (actual_cusp_chart_meridian_isClosedEmbedding γ.val P L hForm flip s).injective
  have hQ (t : ℝ) : πK (q t) ∈ B := by
    refine ⟨Or.inl (mem_range_self t),?_⟩
    change fR t ∉ ball (0 : Plane) (Real.exp R)
    rw [mem_ball,dist_zero_right]
    exact (hOuter t).not_gt
  have hC : Injective c := Subtype.val_injective.comp e.injective
  have hPer : Periodic fR 1 := fun t => congrArg c (hQPer t)
  have hInjR : InjOn fR (Ico (0 : ℝ) 1) := by
    intro x hx y hy he
    exact hSimple hx hy ((hP _).symm.trans ((congrArg p (hC he)).trans (hP _)))
  have hInjShort : InjOn fR (Icc α β) := original_periodic_curve_injOn_short fR hPer hInjR hShort
  let D := rail '' Icc R ρ
  let A := q '' Icc α β
  have hContRail : Continuous rail := d.symm.continuous.comp
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hCarrier : IsCompact (D ∪ A) := (isCompact_Icc.image hContRail).union (isCompact_Icc.image hq)
  have hCarrierB : MapsTo πK (D ∪ A) B := by
    rintro _ (⟨r,hr,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact hRailB hr
    · exact hQ t
  have hEq (x y : ℍ) (hx : x ∈ D ∪ A) (hy : y ∈ D ∪ A) (he : π x = π y) : πK x = πK y :=
    hIV (hBV (hCarrierB hx)) (hBV (hCarrierB hy)) ((hP _).trans (he.trans (hP _).symm))
  have hMixed (r t : ℝ) (hr : r ∈ Icc R ρ) (ht : t ∈ Icc α β) (he : πK (rail r) = πK (q t)) : rail r = q t := by
    have hτ : t = t₀ := hOnlyAt t (by linarith [ht.1,hβ,hShort]) (by linarith [ht.2,hα,hShort])
      ⟨r,(hSameRay r).symm.trans he⟩
    have hqρ : πK (q t₀) = ray ρ := (congrArg πK hPoint).trans (hSameRay ρ)
    have hEqR : r = ρ := hRayInj ((hSameRay r).symm.trans (he.trans (hτ.symm ▸ hqρ)))
    exact (congrArg rail hEqR).trans (hPoint.symm.trans (congrArg q hτ.symm))
  have hInjCarrier : InjOn π (D ∪ A) := by
    intro x hx y hy he
    have hxy := hEq x y hx hy he
    rcases hx with ⟨r,hr,rfl⟩ | ⟨t,ht,rfl⟩ <;> rcases hy with ⟨r',hr',rfl⟩ | ⟨t',ht',rfl⟩
    · exact congrArg rail (hRayInj ((hSameRay r).symm.trans (hxy.trans (hSameRay r'))))
    · exact hMixed r t' hr ht' hxy
    · exact (hMixed r' t hr' ht hxy.symm).symm
    · exact congrArg q (hInjShort ht ht' (congrArg c hxy))
  obtain ⟨U₀,hU₀,hCU₀,hInj₀⟩ := exists_open_projection_injOn_of_compact Γ (D ∪ A) hCarrier hInjCarrier
  let T := ⋃ i, (fixed i).trace
  let U := U₀ ∩ (πK ⁻¹' V ∩ π ⁻¹' Tᶜ)
  let Away := (π ∘ q) '' Icc β (α+1)
  let W := U ∩ π ⁻¹' Awayᶜ
  have hT : IsClosed T := isClosed_iUnion_of_finite (fun i => (isCompact_range (fixed i).map.continuous).isClosed)
  have hU : IsOpen U := hU₀.inter ((hV.preimage (OrbitSurface.continuous_projection K)).inter
    (hT.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ)))
  have hOff : IsClosed Away := (isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp hq)).isClosed
  have hW : IsOpen W := hU.inter (hOff.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ))
  have hDU : D ∪ A ⊆ U := by
    intro x hx
    refine ⟨hCU₀ hx,hBV (hCarrierB hx),?_⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hProtect i) hi ⟨πK x,hCarrierB hx,hP x⟩
  have hDW : D ⊆ W := by
    rintro _ ⟨r,hr,rfl⟩
    refine ⟨hDU (Or.inl ⟨r,hr,rfl⟩),?_⟩
    rintro ⟨t,ht,he⟩
    have hπK : πK (q t) = πK (rail r) := hIV (hBV (hQ t)) (hBV (hRailB hr))
      ((hP _).trans (he.trans (hP _).symm))
    have hτ : t = t₀ := hOnlyAt t (by linarith [ht.1,hβ]) (by linarith [ht.2,hα])
      ⟨r,(hSameRay r).symm.trans hπK.symm⟩
    linarith only [hτ,ht.1,hβ]
  refine ⟨U,W,hU,hW,inter_subset_left,hInj₀.mono inter_subset_left,?_,?_,subset_union_right.trans hDU,hRρ,hDW,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hVInside ⟨πK x,hx.2.1,hP x⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2.1
  · intro i
    apply disjoint_left.mpr
    rintro _ hi ⟨x,hx,rfl⟩
    exact hx.2.2 (mem_iUnion.mpr ⟨i,hi⟩)
  · apply disjoint_left.mpr
    rintro _ h ⟨x,hx,rfl⟩
    exact hx.2 h

end WP.Spectral.RelativeGeodesic
