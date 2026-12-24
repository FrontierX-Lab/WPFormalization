import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNeatKleinGeometry
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNeatStripRestriction
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicBorderClosing

/-! The genuine proper-arc tube in the original finite-cut piece. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ Y

include hs hd hz in
private theorem actual_neat_endpoint_affine_data
    (p : ℝ → OrbitSurface Γ) (Q : C(ℝ, ℍ)) (t : ℝ)
    (hQp : p =ᶠ[𝓝 t] π ∘ Q) (hQT : ContDiffAt ℝ ∞ (fun s => (Q s : ℂ)) t)
    (hReg : deriv (fun s => (Q s : ℂ)) t ≠ 0) (hTrans : orbitCurveTransverseAt Γ Y p t)
    (hFront : Q t ∈ frontier Y) :
    ∃ f : ℂ →ᴬ[ℝ] ℝ, f (klein (Q t)) = 0 ∧
      f.contLinear (deriv (fun s => klein (Q s)) t) ≠ 0 ∧
      ∀ᶠ w in 𝓝 (klein (Q t)), w ∈ klein '' Y ↔ f w ≤ 0 := by
  obtain ⟨c,γ,r,hc,hr,hLine,hNeg,hG⟩ := pieceDomain_full_halfplane_germ Δ F hs hd z hz (Q t) hFront
  let f := centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c γ)) (klein z)
  have hF0 : f (klein (Q t)) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff _ (Q t)).mpr hLine)
  have hF : f.contLinear ≠ 0 := by
    intro he
    have h := f.contLinear_map_vsub (klein z) (klein (Q t))
    rw [he] at h
    change (0 : ℝ) = f (klein z) - f (klein (Q t)) at h
    change f (klein z) < 0 at hNeg
    linarith
  have hSide : ∀ᶠ w in 𝓝 (klein (Q t)), w ∈ klein '' Y ↔ f w ≤ 0 := by
    filter_upwards [ball_mem_nhds (klein (Q t)) hr] with w hw
    exact (hG w hw).2
  exact ⟨f,hF0,actual_neat_lift_affine_transverse (pieceDomain_invariant Δ F z)
    p Q t hQp hQT hReg hTrans f hF hF0 hSide,hSide⟩

include hs hd hz in
/-- Every original proper, transverse arc in the physical finite-cut
surface has an actual open tube in any prescribed relative neighbourhood. -/
theorem finiteCut_neatProperArcTube_actual : NeatProperArcTube Γ Y := by
  classical
  intro a ha W hW haW
  obtain ⟨p,Q,hPQ,hL,hQReg,hQ₀,hQ₁⟩ := smoothProperArc_exists_original_regular_lift a ha
  have hInv : Invariant Γ Y := pieceDomain_invariant Δ F z
  have hLiftY (t : unitInterval) : Q t.val ∈ Y := by
    have h : Q t.val ∈ π ⁻¹' imageDomain Γ Y := by
      rw [mem_preimage,hPQ]
      exact (a t).property
    rwa [preimage_imageDomain Γ Y hInv] at h
  have hInt (t : unitInterval) : Q t.val ∈ interior Y ↔ a t ∈ relativeInterior Γ Y := by
    rw [relativeInterior,mem_preimage,← hPQ]
    exact (Set.ext_iff.mp (preimage_interior Γ Y hInv) (Q t.val)).symm
  have hFront (t : unitInterval) (ht : a t ∉ relativeInterior Γ Y) : Q t.val ∈ frontier Y := by
    rw [frontier, (pieceDomain_closed Δ F z).closure_eq]
    exact ⟨hLiftY t,fun h => ht ((hInt t).mp h)⟩
  have hT₀ : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hT₁ : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  obtain ⟨f₀,hf₀,hD₀,hS₀⟩ := actual_neat_endpoint_affine_data Δ F hs hd z hz p Q 0 (hL 0 hT₀)
    (hQReg 0 hT₀).1 (hQReg 0 hT₀).2 hQ₀ (hFront 0 ha.2.1)
  obtain ⟨f₁,hf₁,hD₁,hS₁⟩ := actual_neat_endpoint_affine_data Δ F hs hd z hz p Q 1 (hL 1 hT₁)
    (hQReg 1 hT₁).1 (hQReg 1 hT₁).2 hQ₁ (hFront 1 ha.2.2.1)
  let q₀ (t : ℝ) := klein (Q t)
  have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    actual_klein_curve_smooth_regular_at Q t (hQReg t ht).1 (hQReg t ht).2
  obtain ⟨q,hq,hEq⟩ := exists_global_twice_smooth_arc_coordinates q₀
    (fun t ht => (hC t ht).1.of_le (by simp))
  have hq₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : q t = q₀ t := (hEq t ht).eq_of_nhds
  have hqD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv q t = deriv q₀ t := (hEq t ht).deriv_eq
  have hInjQ : InjOn (π ∘ Q) (Icc (0 : ℝ) 1) := by
    intro t ht s hs' h
    have hA : a ⟨t,ht⟩ = a ⟨s,hs'⟩ := Subtype.ext
      ((hPQ ⟨t,ht⟩).symm.trans (h.trans (hPQ ⟨s,hs'⟩)))
    exact congrArg Subtype.val (ha.1 hA)
  have hInj : InjOn q (Icc (0 : ℝ) 1) := by
    intro t ht s hs' h
    apply hInjQ ht hs'
    have hK : klein (Q t) = klein (Q s) := (hq₀ _ ht).symm.trans (h.trans (hq₀ _ hs'))
    exact congrArg π (klein_injective hK)
  let K := Q '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Q.continuous
  have hKP : InjOn π K := by
    rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs',rfl⟩ h
    exact congrArg Q (hInjQ ht hs' h)
  obtain ⟨O,hO,hKO,hOP⟩ := exists_open_injective_neighborhood_of_compact_local_injOn hK π
    (OrbitSurface.continuous_projection Γ) hKP (fun x _ => by
      obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
      exact ⟨ball x r,isOpen_ball,mem_ball_self hr,fun a ha b hb h =>
        congrArg Subtype.val (hIso.injective (show π (⟨a,ha⟩ : ball x r).val = π (⟨b,hb⟩ : ball x r).val from h))⟩)
  obtain ⟨A,hA,hAW⟩ := isOpen_induced_iff.mp hW
  let U := O ∩ π ⁻¹' A
  have hU : IsOpen U := hO.inter (hA.preimage (OrbitSurface.continuous_projection Γ))
  have hKU : K ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨hKO (mem_image_of_mem _ ht),?_⟩
    rw [mem_preimage,hPQ ⟨t,ht⟩]
    have h : a ⟨t,ht⟩ ∈ W := haW (mem_range_self _)
    rwa [← hAW] at h
  have hUP := hOP.mono (show U ⊆ O from inter_subset_left)
  let V := klein '' U
  have hV : IsOpen V := klein_chart_openEmbedding.isOpenMap U hU
  have hQV : q '' Icc 0 1 ⊆ V := by
    rintro _ ⟨t,ht,rfl⟩
    rw [hq₀ t ht]
    exact ⟨Q t,hKU (mem_image_of_mem Q ht),rfl⟩
  let P := OpenPartialHomeomorph.ofContinuousOpenRestrict (hUP.toPartialEquiv π U)
      (OrbitSurface.continuous_projection Γ).continuousOn
      ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.comp hU.isOpenMap_subtype_val) hU
  let J := klein_chart_openEmbedding.toOpenPartialHomeomorph klein
  have hJS : J.source = univ := by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
  let B := J.symm.trans P
  have hB (u : ℍ) (hu : u ∈ U) : klein u ∈ B.source ∧ B (klein u) = π u := by
    have huJ : u ∈ J.source := by rw [hJS]; trivial
    have hKJ : klein u ∈ J.symm.source := J.map_source huJ
    have hInvJ : J.symm (klein u) = u := J.left_inv huJ
    have hS : J.symm (klein u) ∈ P.source := hInvJ.symm ▸ hu
    have hApply : B (klein u) = π (J.symm (klein u)) := rfl
    exact ⟨⟨hKJ,hS⟩,hApply.trans (congrArg π hInvJ)⟩
  obtain ⟨G,E,hG,hE,hKE,hEV,hGq,hG₀,hG₁⟩ := exists_actual_neat_affine_strip_chart q hq hInj
    (fun t ht => by rw [hqD t ht]; exact (hC t ht).2) f₀ f₁
    ((congrArg f₀ (hq₀ 0 hT₀)).trans hf₀) ((congrArg f₁ (hq₀ 1 hT₁)).trans hf₁)
    (by rw [hqD 0 hT₀]; exact hD₀) (by rw [hqD 1 hT₁]; exact hD₁) V hV hQV
  have hGv (w : ℝ × ℝ) (hw : w ∈ E.source) : G w ∈ V :=
    hEV (by rw [← hE]; exact E.map_source hw)
  have hGBase (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : G (t,0) = klein (Q t) :=
    (hGq t).trans (hq₀ t ht)
  let H₀ := f₀ ∘ G
  let H₁ := f₁ ∘ G
  have hHC₀ : ContDiff ℝ 1 H₀ := f₀.contDiff.comp hG
  have hHC₁ : ContDiff ℝ 1 H₁ := f₁.contDiff.comp hG
  have hHoriz (f : ℂ →ᴬ[ℝ] ℝ) (t : ℝ) :
      fderiv ℝ (f ∘ G) (t,0) (1,0) = f.contLinear (deriv q t) := by
    have hL : HasDerivAt (fun s : ℝ => (s,(0 : ℝ))) (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
    have hFG := (f.contDiff.comp hG : ContDiff ℝ 1 (f ∘ G)).differentiable (by simp) (t,0)
    have hD := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,(0 : ℝ))) t hFG.hasFDerivAt hL
    have hFq (s : ℝ) : (f ∘ G) (s,0) = (f ∘ q) s := congrArg f (hGq s)
    have hQD := f.hasFDerivAt.comp_hasDerivAt t (hq.differentiable (by simp) t).hasDerivAt
    exact hD.deriv.symm.trans ((congrArg (fun ψ : ℝ → ℝ => deriv ψ t) (funext hFq)).trans hQD.deriv)
  have hHalf (f : ℂ →ᴬ[ℝ] ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hS : ∀ᶠ w in 𝓝 (klein (Q t)), w ∈ klein '' Y ↔ f w ≤ 0) :
      ∀ᶠ v in 𝓝 (t,0), G v ∈ klein '' Y ↔ (f ∘ G) v ≤ 0 := by
    have h := hG.continuous.continuousAt (x := (t,(0 : ℝ))).tendsto
    rw [hGBase t ht] at h
    exact h.eventually hS
  obtain ⟨R,hR,hKR,hRside⟩ := exists_actual_neat_strip_side_neighborhood (klein '' Y) G hG H₀ H₁
    hHC₀ hHC₁ hG₀ hG₁ (by change fderiv ℝ (f₀ ∘ G) (0,0) (1,0) ≠ 0; rw [hHoriz,hqD 0 hT₀]; exact hD₀)
    (by change fderiv ℝ (f₁ ∘ G) (1,0) (1,0) ≠ 0; rw [hHoriz,hqD 1 hT₁]; exact hD₁)
    (hHalf f₀ 0 hT₀ hS₀) (hHalf f₁ 1 hT₁ hS₁)
    (fun t ht => hGBase t ht ▸ mem_image_of_mem klein (hLiftY ⟨t,ht⟩))
    (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
      have hI := (hInt ⟨t,ht'⟩).mpr (ha.2.2.2.1 ⟨t,ht'⟩ ht)
      rw [hGBase t ht']
      exact (Set.ext_iff.mp (preimage_interior_klein_image Y) (Q t)).mpr hI)
  let M := E.trans B
  let S := E.source ∩ R
  have hSM : S ⊆ M.source := by
    intro w hw
    obtain ⟨u,hu,hue⟩ := hGv w hw.1
    have hJ := (hB u hu).1
    rw [hue,← hE] at hJ
    exact ⟨hw.1,hJ⟩
  have hMSide (w : ℝ × ℝ) (hw : w ∈ S) : M w ∈ imageDomain Γ Y ↔ w.1 ∈ unitInterval := by
    obtain ⟨u,hu,hue⟩ := hGv w hw.1
    have hMw : M w = π u := by change B (E w) = π u; rw [hE,← hue]; exact (hB u hu).2
    rw [hMw,← hRside w hw.2,← hue]
    change u ∈ π ⁻¹' imageDomain Γ Y ↔ klein u ∈ klein '' Y
    rw [preimage_imageDomain Γ Y hInv]
    constructor
    · exact mem_image_of_mem klein
    · rintro ⟨v,hv,he⟩
      exact (klein_injective he) ▸ hv
  have hMCore (t : unitInterval) : M (t.val,0) = (a t).val := by
    have h := (hB (Q t.val) (hKU (mem_image_of_mem Q t.property))).2
    change B (E (t.val,0)) = (a t).val
    rw [hE,hGBase _ t.property,h,hPQ]
  refine exists_actual_relative_neat_strip_open_embedding (imageDomain Γ Y) a M S
    (E.open_source.inter hR) hSM (fun w hw => ⟨hKE hw,hKR hw⟩) hMSide hMCore W ?_
  rintro y ⟨⟨w,hw,rfl⟩,hy⟩
  obtain ⟨u,hu,hue⟩ := hGv w hw.1
  have he : M w = π u := by change B (E w) = π u; rw [hE,← hue]; exact (hB u hu).2
  have hm : (⟨M w,hy⟩ : X) ∈ W := by
    rw [← hAW]
    change M w ∈ A
    rw [he]
    exact hu.2
  exact ⟨⟨M w,hy⟩,hm,rfl⟩

end WP.Spectral.RelativeGeodesic
