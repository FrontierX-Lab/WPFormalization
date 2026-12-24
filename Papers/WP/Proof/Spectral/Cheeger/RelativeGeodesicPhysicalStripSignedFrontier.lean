import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPhysicalSignedFrontier

/-! Actual signed defining functions along a parallel metric strip seam. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace WP.Spectral.RelativeGeodesic

open Set Filter Metric _root_.Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.V5.Stage1.FermiCollar

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Gpiece" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "X" => Space Gpiece Y
local notation "K" => ConnectedComponents (boundary Gpiece Y)
local notation "liftIdx" k:max => boundaryComponentLift Δ F hs hd z hz k
local notation "fermi" k:max => actualCutLiftFermiChart Δ (liftIdx k).val.1.val (liftIdx k).val.2
local notation "ell" k:max => finiteCutBoundaryPeriod Δ F hs hd z hz k
local notation "width" k:max => Real.arsinh (1 / Real.sinh (ell k / 2))
local notation "cuff" k:max => closingCuff Δ F hs hd z hz k

private theorem closure_signed_radial_halfplane (r σ : ℝ) (hσ : σ ≠ 0) :
    closure {q : ℝ × ℝ | σ * q.1 < r} = {q : ℝ × ℝ | σ * q.1 ≤ r} := by
  let e := (Homeomorph.mulLeft₀ σ hσ).prodCongr (Homeomorph.refl ℝ)
  have hEq : {q : ℝ × ℝ | σ * q.1 < r} = e ⁻¹' (Iio r ×ˢ univ) := by
    ext q
    change σ * q.1 < r ↔ σ * q.1 < r ∧ True
    simp only [and_true]
  rw [hEq, ← e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous,
    closure_prod_eq, closure_Iio, closure_univ]
  ext q
  change σ * q.1 ≤ r ∧ True ↔ σ * q.1 ≤ r
  simp only [and_true]

private theorem smooth_actual_fermi_signed_radial_level (A : SL(2, ℝ))
    (len r σ τ : ℝ) (hEll : len ≠ 0) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    ∃ f : ℂ → ℝ, (∀ w : ℍ, ContDiffAt ℝ (⊤ : ℕ∞) f (w : ℂ)) ∧
      ∀ q : ℝ × ℝ,
        let w := ((A • fermiPoint q.1 (len * q.2) : ℍ) : ℂ)
        f w = τ * (r - σ * q.1) ∧ fderiv ℝ f w ≠ 0 := by
  let Kmap (q : ℝ × ℝ) := ((A • fermiPoint q.1 (len * q.2) : ℍ) : ℂ)
  have hK : ContDiff ℝ (⊤ : ℕ∞) Kmap := contDiff_actual_fermi_lift A len
  obtain ⟨χ, hχ, hχS⟩ := actual_fermi_lift_smooth_inverse A len hEll
  let f (w : ℂ) := τ * (r - σ * (χ w).1)
  have hfDiff (w : ℍ) : ContDiffAt ℝ (⊤ : ℕ∞) f (w : ℂ) :=
    contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul (hχS w).fst))
  have hfK : f ∘ Kmap = (fun q : ℝ × ℝ => τ * (r - σ * q.1)) := by
    funext q
    change τ * (r - σ * (χ (Kmap q)).1) = _
    rw [hχ q]
  refine ⟨f, hfDiff, fun q => ⟨congrFun hfK q, ?_⟩⟩
  let w : ℍ := A • fermiPoint q.1 (len * q.2)
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have hR : HasFDerivAt ((fun _ : ℝ × ℝ => r) - σ • Prod.fst)
      (-(σ • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
    simpa only [zero_sub] using (hasFDerivAt_const r q).sub (hfst.const_smul σ)
  have hModel : (fun u : ℝ × ℝ => τ * (r - σ * u.1)) =
      τ • ((fun _ : ℝ × ℝ => r) - σ • Prod.fst) := by
    funext v
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hModelD : fderiv ℝ (fun u : ℝ × ℝ => τ * (r - σ * u.1)) q =
      τ • -(σ • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    rw [hModel]
    exact (hR.const_smul τ).fderiv
  have hComp := (((hfDiff w).differentiableAt (by simp)).hasFDerivAt.comp q
    (hK.differentiable (by simp) q).hasFDerivAt).fderiv
  intro hZero
  change fderiv ℝ (f ∘ Kmap) q = fderiv ℝ f (Kmap q) ∘SL fderiv ℝ Kmap q at hComp
  rw [hfK, hModelD, hZero, ContinuousLinearMap.zero_comp] at hComp
  have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) hComp
  have hFst : (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) = 1 := rfl
  have h' : τ * -(σ * 1) = 0 := by
    simpa only [smul_apply, smul_eq_mul, neg_apply, hFst, zero_apply] using h
  exact (mul_ne_zero hτ (neg_ne_zero.mpr (mul_ne_zero hσ one_ne_zero))) h'

private theorem signed_frontier_of_radial_chart
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (chart : U → Space Γ C) (hChart : IsOpenEmbedding chart)
    (up : U → ℍ) (hUp : IsOpenEmbedding up) (hInside : range up ⊆ interior C)
    (hπ : ∀ q, (chart q).val = OrbitSurface.projection Γ (up q))
    {V : Set (Space Γ C)} (hV : IsOpen V) (r σ : ℝ) (hσ : σ ≠ 0)
    (hRadial : ∀ q : U, chart q ∈ V ↔ σ * q.val.1 < r)
    (q₀ : U) (fill : Bool) (f : ℂ → ℝ)
    (hSmooth : ∀ q, ContDiffAt ℝ (⊤ : ℕ∞) f (up q : ℂ))
    (hValue : ∀ q, f (up q : ℂ) = (if fill then 1 else -1) * (r - σ * q.val.1))
    (hNonzero : ∀ q, fderiv ℝ f (up q : ℂ) ≠ 0) :
    PhysicalSignedFrontierNeighborhood Γ C (if fill then V else (closure V)ᶜ)
      (chart q₀) := by
  let p : U → ℝ × ℝ := Subtype.val
  have hSide : chart ⁻¹' V = p ⁻¹' {q : ℝ × ℝ | σ * q.1 < r} := Set.ext hRadial
  have hCl : chart ⁻¹' closure V = p ⁻¹' {q : ℝ × ℝ | σ * q.1 ≤ r} := by
    rw [hChart.isOpenMap.preimage_closure_eq_closure_preimage hChart.continuous, hSide,
      ← hU.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
        continuous_subtype_val, closure_signed_radial_halfplane r σ hσ]
  have hUpper : chart ⁻¹' (closure V)ᶜ = p ⁻¹' {q : ℝ × ℝ | r < σ * q.1} := by
    rw [preimage_compl, hCl]
    ext q
    change (¬ σ * q.val.1 ≤ r) ↔ r < σ * q.val.1
    exact not_le
  have hFrontLower : chart ⁻¹' frontier V = {q : U | σ * q.val.1 = r} := by
    rw [frontier, hV.interior_eq, preimage_sdiff, hCl, hSide]
    ext q
    change (σ * q.val.1 ≤ r ∧ ¬ σ * q.val.1 < r) ↔ σ * q.val.1 = r
    rw [not_lt, le_antisymm_iff]
  have hClosureUpper : chart ⁻¹' closure (closure V)ᶜ =
      p ⁻¹' {q : ℝ × ℝ | r ≤ σ * q.1} := by
    rw [hChart.isOpenMap.preimage_closure_eq_closure_preimage hChart.continuous, hUpper,
      ← hU.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
        continuous_subtype_val]
    have hLow : {q : ℝ × ℝ | r < σ * q.1} = {q | (-σ) * q.1 < -r} := by
      ext q
      change r < σ * q.1 ↔ (-σ) * q.1 < -r
      rw [neg_mul, neg_lt_neg_iff]
    rw [hLow, closure_signed_radial_halfplane (-r) (-σ) (neg_ne_zero.mpr hσ)]
    ext q
    change (-σ) * q.val.1 ≤ -r ↔ r ≤ σ * q.val.1
    rw [neg_mul, neg_le_neg_iff]
  have hFrontUpper : chart ⁻¹' frontier (closure V)ᶜ = {q : U | σ * q.val.1 = r} := by
    rw [frontier, isClosed_closure.isOpen_compl.interior_eq, preimage_sdiff, hClosureUpper,
      hUpper]
    ext q
    change (r ≤ σ * q.val.1 ∧ ¬ r < σ * q.val.1) ↔ σ * q.val.1 = r
    rw [not_lt, le_antisymm_iff, and_comm]
  have hRead (E : Set (Space Γ C)) (q : U) :
      OrbitSurface.projection Γ (up q) ∈ Subtype.val '' E ↔ q ∈ chart ⁻¹' E := by
    rw [← hπ q]
    change (chart q).val ∈ Subtype.val '' E ↔ chart q ∈ E
    constructor
    · rintro ⟨y, hy, he⟩
      exact (Subtype.ext he : y = chart q) ▸ hy
    · exact fun h => mem_image_of_mem _ h
  refine ⟨range up, up q₀, f, hUp.isOpen_range, hInside, mem_range_self q₀, (hπ q₀).symm,
    ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ he
    exact congrArg up (hChart.injective (Subtype.ext ((hπ q).trans (he.trans (hπ q').symm))))
  · rintro _ ⟨q, rfl⟩
    refine ⟨hSmooth q, ?_, ?_, fun _ => hNonzero q⟩
    · rw [hValue q, hRead]
      cases fill
      · change 0 < -1 * (r - σ * q.val.1) ↔ q ∈ chart ⁻¹' (closure V)ᶜ
        rw [hUpper, neg_one_mul, neg_pos]
        exact sub_neg
      · change 0 < 1 * (r - σ * q.val.1) ↔ q ∈ chart ⁻¹' V
        rw [hSide, one_mul]
        exact sub_pos
    · rw [hValue q, hRead]
      cases fill
      · change -1 * (r - σ * q.val.1) = 0 ↔ q ∈ chart ⁻¹' frontier (closure V)ᶜ
        rw [hFrontUpper, neg_one_mul, neg_eq_zero, sub_eq_zero]
        exact eq_comm
      · change 1 * (r - σ * q.val.1) = 0 ↔ q ∈ chart ⁻¹' frontier V
        rw [hFrontLower, one_mul, sub_eq_zero]
        exact eq_comm

/-- On the metric strip of a genuine boundary circle, either seam
assignment has an actual smooth upstairs signed defining function. -/
theorem finiteCut_metric_strip_signed_frontier (k : K) {r : ℝ} (hr : 0 < r)
    (hrw : r < width k) {V : Set X}
    (hV : V = {x : X | infDist x.val (cuff k) < r})
    (hInternal : frontier V ⊆ relativeInterior Gpiece Y)
    {x : X} (hx : x ∈ frontier V) (fill : Bool) :
    PhysicalSignedFrontierNeighborhood Gpiece Y
      (if fill then V else (closure V)ᶜ) x := by
  let d (y : X) := infDist y.val (cuff k)
  have hdC : Continuous d := (continuous_infDist_pt (s := cuff k)).comp continuous_subtype_val
  have hOpenV : IsOpen V := by
    rw [hV]
    exact isOpen_lt hdC continuous_const
  have hClosV : closure V ⊆ {y | d y ≤ r} := by
    rw [hV]
    exact closure_minimal (fun y (hy : d y < r) => show d y ≤ r from hy.le)
      (isClosed_le hdC continuous_const)
  have hxR : d x = r := by
    refine le_antisymm (hClosV hx.1) (not_lt.mp ?_)
    intro h
    apply hx.2
    rw [hOpenV.interior_eq, hV]
    exact h
  obtain ⟨σ, q₀, U, hq₀, chart, hσ, hU, hChart, hRange, hPoint, hCoords⟩ :=
    finiteCut_metric_strip_local_fermi_coordinates Δ F hs hd z hz k hr hrw hxR
      (hInternal hx) univ isOpen_univ (mem_univ _)
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let up : U → ℍ := (fermi k).symm ∘ (Subtype.val : U → ℝ × ℝ)
  have hUp : IsOpenEmbedding up :=
    (fermi k).symm.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal
  let A := actualCutLiftFrame Δ (liftIdx k).val.1.val (liftIdx k).val.2
  let τ : ℝ := if fill then 1 else -1
  have hτ : τ ≠ 0 := by dsimp [τ]; split <;> norm_num
  obtain ⟨f, hfDiff, hFermi⟩ := smooth_actual_fermi_signed_radial_level A (ell k) r σ τ
    (finiteCutBoundaryPeriod_pos Δ F hs hd z hz k).ne' hσne hτ
  have hUpK (q : U) : up q = A • fermiPoint q.val.1 (ell k * q.val.2) :=
    actualCutLiftFermiChart_symm_frame Δ (liftIdx k).val.1.val (liftIdx k).val.2 q.val
  have hπ (q : U) : (chart q).val = OrbitSurface.projection Gpiece (up q) := (hCoords q).1
  have hInside : range up ⊆ interior Y := by
    rintro _ ⟨q, rfl⟩
    rw [← preimage_interior Gpiece Y (pieceDomain_invariant Δ F z)]
    change OrbitSurface.projection Gpiece (up q) ∈ interior (imageDomain Gpiece Y)
    rw [← hπ q]
    exact (hRange (mem_range_self q)).1
  have hRadial (q : U) : chart q ∈ V ↔ σ * q.val.1 < r := by
    rw [hV]
    change infDist (chart q).val (cuff k) < r ↔ _
    rw [(hCoords q).2]
  have hValue (q : U) : f (up q : ℂ) = τ * (r - σ * q.val.1) := by
    rw [hUpK]
    exact (hFermi q.val).1
  have hNonzero (q : U) : fderiv ℝ f (up q : ℂ) ≠ 0 := by
    rw [hUpK]
    exact (hFermi q.val).2
  rw [← hPoint]
  exact signed_frontier_of_radial_chart hU chart hChart up hUp hInside hπ hOpenV
    r σ hσne hRadial ⟨q₀, hq₀⟩ fill f (fun q => hfDiff (up q)) hValue hNonzero

end WP.Spectral.RelativeGeodesic
