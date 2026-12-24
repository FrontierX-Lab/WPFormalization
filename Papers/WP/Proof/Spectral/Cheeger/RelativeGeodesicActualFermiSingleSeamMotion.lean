import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualMeridianGraphMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiRadialCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood
import Mathlib.Algebra.Field.Periodic

/-! Place the transverse seam of the literal original lifted Fermi
contour on its physical target parallel in the actual cut. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem rendered_sole_meridian_closed_segment {J : Set Plane} (hJ : IsJordanCurve J)
    (hOrigin : (0 : Plane) ∈ inside J) {R ρ : ℝ} (hR : R < ρ)
    (hAvoid : Disjoint (closedBall (0 : Plane) (Real.exp R)) J)
    (m : ℝ → Plane) (hm : Continuous m) (hNorm : ∀ r, ‖m r‖ = Real.exp r)
    (hContact : m ρ ∈ J) (hUnique : ∀ r, m r ∈ J → r = ρ) :
    MapsTo m (Icc R ρ) (closedRegion J \ ball (0 : Plane) (Real.exp R)) := by
  have hSep := jordan_curve_theorem hJ
  have hDisk : closedBall (0 : Plane) (Real.exp R) ⊆ inside J := by
    have hCover : closedBall (0 : Plane) (Real.exp R) ⊆ inside J ∪ outside J := by
      rw [inside_union_outside]
      exact disjoint_left.mp hAvoid
    apply (((convex_closedBall (0 : Plane) (Real.exp R)).isPreconnected).subset_or_subset
      hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hCover).resolve_right
    intro ho
    exact disjoint_left.mp disjoint_inside_outside hOrigin (ho (mem_closedBall_self (Real.exp_pos R).le))
  have hStart : m R ∈ inside J := hDisk (by rw [mem_closedBall,dist_zero_right,hNorm])
  have hLower : m '' Iio ρ ⊆ inside J := by
    have hCover : m '' Iio ρ ⊆ inside J ∪ outside J := by
      rw [inside_union_outside]
      rintro _ ⟨r,hr,rfl⟩ hJr
      exact hr.ne (hUnique r hJr)
    apply (((convex_Iio ρ).isPreconnected).image m hm.continuousOn).subset_or_subset
      hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hCover |>.resolve_right
    intro ho
    exact disjoint_left.mp disjoint_inside_outside hStart (ho (mem_image_of_mem m hR))
  intro r hr
  refine ⟨?_,?_⟩
  · rcases hr.2.eq_or_lt with he | he
    · exact Or.inl (he.symm ▸ hContact)
    · exact Or.inr (hLower (mem_image_of_mem m he))
  · rw [mem_ball,dist_zero_right,hNorm,Real.exp_lt_exp]
    exact hr.1.not_gt

/-- The unique actual closed cyclic Fermi ray meets the outer
at one written contact. The entire physical radial segment from its
literal lifted foot to the round reference belongs to the closed shell. -/
theorem actual_original_outer_fermi_closed_single_seam_segment
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (s R : ℝ)
    (q : ℝ → ℍ) (hDeck : ∀ t, q (t+1) = γ • q t) (t₀ : ℝ) (n : ℤ) :
    let P := conjugator γ hγ
    let K := Subgroup.zpowers γ
    let πK := OrbitSurface.projection K
    let e := original_fermi_jordan_rendering γ hγ
    let fR (t : ℝ) := (e (πK (q t))).val
    let B := (fun x : OrbitSurface K => (e x).val) ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
    let ray (r : ℝ) := πK (P • fermiPoint r s)
    let S := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    let θ (t : ℝ) := (originalFermiSecantChart P (q t)).re
    let ρ := (originalFermiSecantChart P (q t₀)).im
    let W (r : ℝ) := P • fermiPoint r (θ t₀)
    IsJordanCurve (range fR) → (0 : Plane) ∈ inside (range fR) → (∀ t, Real.exp R < ‖fR t‖) →
    S = {t₀} → θ t₀ = s+(n : ℝ)*translationLength γ →
    R < ρ ∧ q t₀ = W ρ ∧ (∀ r, πK (W r) = ray r) ∧ MapsTo (πK ∘ W) (Icc R ρ) B := by
  let P := conjugator γ hγ
  let K := Subgroup.zpowers γ
  let πK := OrbitSurface.projection K
  let e := original_fermi_jordan_rendering γ hγ
  let c (x : OrbitSurface K) := (e x).val
  let fR (t : ℝ) := c (πK (q t))
  let B := c ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
  let d := originalFermiSecantChart P
  let θ (t : ℝ) := (d (q t)).re
  let ρ := (d (q t₀)).im
  let W (r : ℝ) := P • fermiPoint r (θ t₀)
  let W₀ (r : ℝ) := P • fermiPoint r s
  let ray (r : ℝ) := πK (W₀ r)
  let m (r : ℝ) := c (ray r)
  change IsJordanCurve (range fR) → _
  intro hJ hOrigin hOuter hOnly hAngle
  have hPoint : q t₀ = W ρ := by
    apply d.injective
    rw [originalFermiSecantChart_point]
  let a : K := ⟨(γ : SL(2, ℝ))^n,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩
  let b : K := ⟨γ,Subgroup.mem_zpowers _⟩
  have hSameRay (r : ℝ) : πK (W r) = ray r := by
    have he : W r = ((γ : SL(2, ℝ))^n) • W₀ r := by
      apply d.injective
      change d (P • fermiPoint r (θ t₀)) = _
      rw [originalFermiSecantChart_point,original_fermi_secant_chart_deck_zpow]
      change (⟨θ t₀,r⟩ : ℂ) = d (P • fermiPoint r s) + _
      rw [originalFermiSecantChart_point]
      apply Complex.ext
      · simpa only [Complex.add_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,
          Complex.ofReal_im,mul_zero,sub_zero] using hAngle
      · simp only [Complex.add_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,
          Complex.ofReal_im,mul_zero,zero_mul,add_zero]
    exact (congrArg πK he).trans (OrbitSurface.projection_smul K a (W₀ r))
  have hNorm : ∀ r, ‖m r‖ = Real.exp r := (original_fermi_rendered_meridian_segment (γ : SL(2, ℝ)) hγ s).1
  have hmCont : Continuous m := continuous_subtype_val.comp (e.continuous.comp
    (actual_fermi_cyclic_meridian_isClosedEmbedding (γ : SL(2, ℝ)) hγ s).continuous)
  have hInjC : Injective c := Subtype.val_injective.comp e.injective
  have hRayInj : Injective ray := (actual_fermi_cyclic_meridian_isClosedEmbedding (γ : SL(2, ℝ)) hγ s).injective
  have hFoot : πK (q t₀) = ray ρ := (congrArg πK hPoint).trans (hSameRay ρ)
  have hmFoot : m ρ = fR t₀ := (congrArg c hFoot).symm
  have hRρ : R < ρ := by
    apply Real.exp_lt_exp.mp
    rw [←hNorm ρ,hmFoot]
    exact hOuter t₀
  have hPer : Periodic (πK ∘ q) 1 := by
    intro t
    change πK (q (t+1)) = πK (q t)
    rw [hDeck]
    exact OrbitSurface.projection_smul K b (q t)
  have hUnique (r : ℝ) (hr : m r ∈ range fR) : r = ρ := by
    obtain ⟨t,ht⟩ := hr
    obtain ⟨u,hu,hEq⟩ := hPer.exists_mem_Ico₀ zero_lt_one t
    have hU : πK (q u) = ray r := hEq.symm.trans (hInjC ht)
    have hEvent : u ∈ Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray := ⟨hu,⟨r,hU.symm⟩⟩
    have hu' : u = t₀ := mem_singleton_iff.mp (hOnly ▸ hEvent)
    have hU' : πK (q t₀) = ray r := hu' ▸ hU
    exact hRayInj (hU'.symm.trans hFoot)
  have hAvoid : Disjoint (closedBall (0 : Plane) (Real.exp R)) (range fR) := by
    apply disjoint_left.mpr
    rintro _ h ⟨t,rfl⟩
    exact (hOuter t).not_ge (by simpa only [mem_closedBall,dist_zero_right] using h)
  have hSegment : MapsTo m (Icc R ρ) (closedRegion (range fR) \ ball (0 : Plane) (Real.exp R)) :=
    rendered_sole_meridian_closed_segment hJ hOrigin hRρ hAvoid m hmCont hNorm ⟨t₀,hmFoot.symm⟩ hUnique
  refine ⟨hRρ,hPoint,hSameRay,?_⟩
  intro r hr
  change c (πK (W r)) ∈ closedRegion (range fR) \ ball (0 : Plane) (Real.exp R)
  rw [hSameRay]
  exact hSegment hr

/-- The sole outer Fermi contact determines the entire physical cutting
rail, from its literal old lifted foot to the actual target parallel.
A compactly supported cut motion puts both original endpoint germs on
that parallel and retains the exact original angular parameter. -/
theorem exists_actual_outer_fermi_single_seam_germs_on_target {ι : Type*} [Finite ι]
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (s R : ℝ)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) (hDeck : ∀ t, q (t+1) = γ • q t)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (t₀ : ℝ) (n : ℤ) :
    let P := conjugator γ hγ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_fermi_jordan_rendering γ hγ
    let fR (t : ℝ) := (e (πK (q t))).val
    let B := (fun x : OrbitSurface K => (e x).val) ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
    let ray (r : ℝ) := πK (P • fermiPoint r s)
    let S := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    let θ (t : ℝ) := (originalFermiSecantChart P (q t)).re
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      B ⊆ V → (∀ i, Disjoint (fixed i).trace (p '' B)) →
      IsJordanCurve (range fR) → (0 : Plane) ∈ inside (range fR) → (∀ t, Real.exp R < ‖fR t‖) →
      S = {t₀} → θ t₀ = s+(n : ℝ)*translationLength (γ : SL(2, ℝ)) → deriv θ t₀ ≠ 0 →
      ∃ (U : Set ℍ) (M : CompactCutIsotopy Γ C),
        IsOpen U ∧ InjOn (OrbitSurface.projection Γ) U ∧ πK '' U ⊆ V ∧
        (∀ (t : unitInterval) x, OrbitSurface.projection Γ x ∉ OrbitSurface.projection Γ '' U → M.coverLift (t,x) = x) ∧
        (∀ᶠ t in 𝓝 t₀, M.coverLift (1,q t) = P • fermiPoint R (θ t)) ∧
        (∀ᶠ t in 𝓝 (t₀+1), M.coverLift (1,q t) = P • fermiPoint R (θ t)) ∧
        (∀ i (t : unitInterval) x, OrbitSurface.projection Γ x ∈ (fixed i).trace → M.coverLift (t,x) = x) := by
  let π := OrbitSurface.projection Γ
  let P := conjugator γ hγ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  let e := original_fermi_jordan_rendering γ hγ
  let c (x : OrbitSurface K) := (e x).val
  let fR (t : ℝ) := c (πK (q t))
  let B := c ⁻¹' (closedRegion (range fR) \ ball 0 (Real.exp R))
  let d := originalFermiSecantChart P
  let θ (t : ℝ) := (d (q t)).re
  let ρ := (d (q t₀)).im
  let W (r : ℝ) := P • fermiPoint r (θ t₀)
  let W₀ (r : ℝ) := P • fermiPoint r s
  let ray (r : ℝ) := πK (W₀ r)
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hIV hInside hBV hProtect hJ hOrigin hOuter hOnly hAngle hTrans
  have hKproj (x : ℍ) : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ hK x
  obtain ⟨hRρ,hPoint,hSameRay,hSegment⟩ := actual_original_outer_fermi_closed_single_seam_segment
    (γ : SL(2, ℝ)) hγ s R q hDeck t₀ n hJ hOrigin hOuter hOnly hAngle
  have hRayInj : Injective ray := (actual_fermi_cyclic_meridian_isClosedEmbedding (γ : SL(2, ℝ)) hγ s).injective
  let T := ⋃ i, (fixed i).trace
  let D := W '' Icc R ρ
  have hWCont : Continuous W := (continuous_const_smul P).comp
    (fermiChart.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hD : IsCompact D := isCompact_Icc.image hWCont
  have hDB (x : ℍ) (hx : x ∈ D) : πK x ∈ B := by
    obtain ⟨r,hr,rfl⟩ := hx
    exact hSegment hr
  have hDInj : InjOn π D := by
    rintro _ ⟨r,hr,rfl⟩ _ ⟨t,ht,rfl⟩ he
    have hπK : πK (W r) = πK (W t) := hIV (hBV (hDB _ ⟨r,hr,rfl⟩)) (hBV (hDB _ ⟨t,ht,rfl⟩))
      ((hKproj _).trans (he.trans (hKproj _).symm))
    exact congrArg W (hRayInj ((hSameRay r).symm.trans (hπK.trans (hSameRay t))))
  obtain ⟨U₀,hU₀,hDU₀,hInj₀⟩ := exists_open_projection_injOn_of_compact Γ D hD hDInj
  let U := U₀ ∩ (πK ⁻¹' V ∩ π ⁻¹' Tᶜ)
  have hT : IsClosed T := isClosed_iUnion_of_finite (fun i => (isCompact_range (fixed i).map.continuous).isClosed)
  have hU : IsOpen U := hU₀.inter ((hV.preimage (OrbitSurface.continuous_projection K)).inter
    (hT.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ)))
  have hDU : D ⊆ U := by
    intro x hx
    have hDBx := hDB x hx
    refine ⟨hDU₀ hx,hBV hDBx,?_⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hProtect i) hi ⟨πK x,hDBx,hKproj x⟩
  have hUV : πK '' U ⊆ V := by rintro _ ⟨x,hx,rfl⟩; exact hx.2.1
  have hUInside : π '' U ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hInside ⟨πK x,hx.2.1,hKproj x⟩
  let fixedPoints := π ⁻¹' T
  have hUFree : Disjoint (π '' fixedPoints) (π '' U) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy.2.2 (he.symm ▸ hx)
  have hTrack (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : P • fermiPoint (ρ+t*(R-ρ)) (θ t₀) ∈ U := by
    apply hDU
    refine ⟨ρ+t*(R-ρ),?_,rfl⟩
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hRρ.le)],
      by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hRρ.le)]⟩
  obtain ⟨M,hM,hGerm,hFixed⟩ := exists_actual_cut_motion_flattening_original_meridian_lift
    U hU (hInj₀.mono inter_subset_left) hUInside P q hq t₀ R fixedPoints hUFree hTrans hTrack
  have hOff (t : unitInterval) (x : ℍ) (hx : π x ∉ π '' U) : M.coverLift (t,x) = x :=
    M.coverLift_eq_self_of_projected_fixed x (fun u => hM u (π x) hx) t
  have hShift (t : ℝ) : θ (t+1) = θ t + translationLength (γ : SL(2, ℝ)) := by
    have h := congrArg Complex.re (original_fermi_secant_chart_periodic_lift_step (γ : SL(2, ℝ)) hγ q hDeck t)
    simpa only [Complex.add_re,Complex.ofReal_re] using h
  have hToward : Tendsto (fun t : ℝ => t-1) (𝓝 (t₀+1)) (𝓝 t₀) := by
    have h := (continuous_id.sub (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))).continuousAt (x := t₀+1)
    change Tendsto (fun t : ℝ => t-1) (𝓝 (t₀+1)) (𝓝 ((t₀+1)-1)) at h
    simpa only [add_sub_cancel_right] using h
  have hGerm' : ∀ᶠ t in 𝓝 (t₀+1), M.coverLift (1,q t) = P • fermiPoint R (θ t) := by
    filter_upwards [hToward.eventually hGerm] with t h
    have he : q t = γ • q (t-1) := by simpa only [sub_add_cancel] using hDeck (t-1)
    have hθ : θ t = θ (t-1)+translationLength (γ : SL(2, ℝ)) := by simpa only [sub_add_cancel] using hShift (t-1)
    calc
      M.coverLift (1,q t) = γ • M.coverLift (1,q (t-1)) := (congrArg (fun v => M.coverLift (1,v)) he).trans
        (M.coverLift_smul 1 γ (q (t-1)))
      _ = γ • (P • fermiPoint R (θ (t-1))) := congrArg (fun x : ℍ => γ • x) h
      _ = P • fermiPoint R (θ t) := (fermiPoint_deck_angular_step (γ : SL(2, ℝ)) hγ R (θ (t-1))).trans
        (congrArg (fun u => P • fermiPoint R u) hθ.symm)
  exact ⟨U,M,hU,hInj₀.mono inter_subset_left,hUV,hOff,hGerm,hGerm',
    fun i t x hx => hFixed t x (mem_iUnion.mpr ⟨i,hx⟩)⟩

end WP.Spectral.RelativeGeodesic
