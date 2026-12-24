import Papers.WP.Proof.Geometry.MarkedParabolicPants.MarkedTransportDerivative
import Papers.WP.Proof.Geometry.MarkedParabolicPants.MarkedCompactOrbitInjectivity

/-! Compact uniform inversion of an actual marked smooth family after
restricting to the saturation of compact representatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Filter Function Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

structure ShortIntervalMarkedTransport
    (I : Set ℝ) (s₀ : ℝ) (ρ : FreeGroup Bool →* SL(2,ℝ))
    (moving : ℝ → FreeGroup Bool →* SL(2,ℝ))
    (K W : Set ℍ) (φ : ℝ → ℍ → ℍ) where
  radius : ℝ
  radius_pos : 0 < radius
  source : Set ℍ
  source_open : IsOpen source
  source_contains : K ⊆ source
  source_inside : source ⊆ W
  interval_inside : Ioo (s₀-radius) (s₀+radius) ⊆ I
  invariant : ∀ g : FreeGroup Bool, ∀ z ∈ source, ρ g • z ∈ source
  inverse : ℝ → ℍ → ℍ
  base : ∀ z ∈ source, φ s₀ z = z
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun (p : ℝ × ℂ) => planeExpression (φ p.1) p.2)
    (Ioo (s₀-radius) (s₀+radius) ×ˢ (((↑) : ℍ → ℂ) '' source))
  image_open : IsOpen {p : ℝ × ℂ | p.1∈Ioo (s₀-radius) (s₀+radius) ∧
    ∃ z∈source, (φ p.1 z : ℂ)=p.2}
  inverse_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun (p : ℝ × ℂ) => planeExpression (inverse p.1) p.2)
    {p : ℝ × ℂ | p.1∈Ioo (s₀-radius) (s₀+radius) ∧
      ∃ z∈source, (φ p.1 z : ℂ)=p.2}
  same_fibre : ∀ s∈Ioo (s₀-radius) (s₀+radius),
    IsOpenEmbedding (fun z : source => φ s z.val) ∧
    (∀ z∈source, inverse s (φ s z) = z) ∧
    (∀ z∈φ s '' source, inverse s z∈source ∧ φ s (inverse s z)=z) ∧
    (∀ g : FreeGroup Bool, ∀ z∈source, φ s (ρ g • z) = moving s g • φ s z)

theorem exists_shortInterval_marked_transport
    {I : Set ℝ} (hI : IsOpen I) {s₀ : ℝ} (hI₀ : s₀ ∈ I)
    (ρ : FreeGroup Bool →* SL(2,ℝ))
    {moving : ℝ → FreeGroup Bool →* SL(2,ℝ)} (hMove : ∀ g, SmoothMatrixEntries I (fun s => moving s g))
    {K W : Set ℍ} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {φ : ℝ → ℍ → ℍ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun (p : ℝ × ℂ) => planeExpression (φ p.1) p.2)
      (I ×ˢ (((↑) : ℍ → ℂ) '' W)))
    (hInv : ∀ g : FreeGroup Bool, ∀ z ∈ W, ρ g • z ∈ W)
    (hEq : ∀ s ∈ I, ∀ g : FreeGroup Bool, ∀ z ∈ W, φ s (ρ g • z) = moving s g • φ s z)
    (hBase : ∀ z ∈ W, φ s₀ z = z)
    {V : Set ℝ} (hV : IsCompact V) (hV₀ : s₀ ∈ interior V) (hVI : V ⊆ I)
    (hMover : ∀ L : Set ℍ, IsCompact L →
      ({g : FreeGroup Bool | ∃ s ∈ V, ∃ z ∈ L, moving s g • z ∈ L} : Set (FreeGroup Bool)).Finite) :
    Nonempty (ShortIntervalMarkedTransport I s₀ ρ moving K W φ) := by
  classical
  let D₀ := I ×ˢ (((↑) : ℍ → ℂ) '' W)
  let G := markedTotalPlane φ
  have hD₀ : IsOpen D₀ := hI.prod (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hW)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G D₀ := contDiff_fst.contDiffOn.prodMk hφ
  let e (p : ℝ × ℍ) : ℝ × ℂ := (p.1,p.2)
  have he : Continuous e := continuous_fst.prodMk (UpperHalfPlane.continuous_coe.comp continuous_snd)
  have hei : Injective e := by
    intro a b h
    exact Prod.ext (congrArg (Prod.fst : ℝ × ℂ → ℝ) h)
      (UpperHalfPlane.coe_injective (congrArg (Prod.snd : ℝ × ℂ → ℂ) h))
  let H (p : ℝ × ℍ) : ℍ := φ p.1 p.2
  have hH : ContinuousOn H (I ×ˢ W) := by
    apply UpperHalfPlane.isEmbedding_coe.isInducing.continuousOn_iff.mpr
    refine (hφ.continuousOn.comp he.continuousOn ?_).congr ?_
    · intro p hp
      exact ⟨hp.1,mem_image_of_mem _ hp.2⟩
    · intro p _
      exact (planeExpression_coe _ _).symm
  have hBaseNbr (x : ℍ) (hx : x ∈ W) :
      (fun z : ℂ => planeExpression (φ s₀) z) =ᶠ[𝓝 (x : ℂ)] id := by
    have hOpen := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap W hW
    filter_upwards [hOpen.mem_nhds (mem_image_of_mem _ hx)] with z hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [planeExpression_coe,hBase _ hy]
    rfl
  have hLocal (z : ℍ) (hz : z ∈ W) :
      ∃ T : Set (ℝ × ℍ), IsOpen T ∧ (s₀,z) ∈ T ∧
        InjOn (fun p : ℝ × ℍ => (p.1,φ p.1 p.2)) T := by
    have hd : (s₀,(z : ℂ)) ∈ D₀ := ⟨hI₀,mem_image_of_mem _ hz⟩
    obtain ⟨E,hE,hEz,_⟩ := total_family_local_inverse_at_identity s₀ z
      ((hφ _ hd).contDiffAt (hD₀.mem_nhds hd)) (hBaseNbr z hz)
    refine ⟨e ⁻¹' E.source,E.open_source.preimage he,hEz,?_⟩
    intro x hx y hy hxy
    apply hei
    apply E.injOn hx hy
    rw [hE]
    simpa only [G,e,markedTotalPlane,planeExpression_coe] using congrArg e hxy
  have hDeriv0 (z : ℍ) (hz : z ∈ W) : (fderiv ℝ G (s₀,(z : ℂ))).IsInvertible := by
    have hd : (s₀,(z : ℂ)) ∈ D₀ := ⟨hI₀,mem_image_of_mem _ hz⟩
    have hf := ((hφ _ hd).contDiffAt (hD₀.mem_nhds hd)).differentiableAt (by norm_num)
    obtain ⟨E,hE⟩ := total_family_derivative_at_identity s₀ z hf (hBaseNbr z hz)
    exact ⟨E,hE.fderiv.symm⟩
  obtain ⟨C,hC,hKC,hCW⟩ := exists_compact_between hK hW hKW
  let U := markedSaturation ρ (interior C)
  have hU : IsOpen U := isOpen_markedSaturation ρ isOpen_interior
  have hKU : K ⊆ U := hKC.trans (subset_markedSaturation _ _)
  have hUW : U ⊆ W := by
    intro z hz
    obtain ⟨g,x,hx,rfl⟩ := mem_iUnion.mp hz
    exact hInv g x (hCW (interior_subset hx))
  have hUInv (g : FreeGroup Bool) (z : ℍ) (hz : z ∈ U) : ρ g • z ∈ U := by
    obtain ⟨a,x,hx,rfl⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨g*a,x,hx,?_⟩
    change ρ (g*a) • x = ρ g • (ρ a • x)
    rw [map_mul,mul_smul]
  obtain ⟨J,hJ,hJ₀,hJI,hJInj⟩ := orbit_saturation_injective_of_compact_local
    hI hI₀ hW hCW hC hInv hH hBase hLocal hEq hV hV₀ hVI hMover
  let R := D₀ ∩ {p | (fderiv ℝ G p).IsInvertible}
  have hR : IsOpen R := isOpen_invertible_derivative_locus hD₀ hG
  let C' := ((↑) : ℍ → ℂ) '' C
  have hC' : IsCompact C' := hC.image UpperHalfPlane.continuous_coe
  have hRcov : ({s₀} : Set ℝ) ×ˢ C' ⊆ R := by
    rintro ⟨s,u⟩ ⟨hs,hu⟩
    change s = s₀ at hs
    subst s
    obtain ⟨z,hz,rfl⟩ := hu
    exact ⟨⟨hI₀,mem_image_of_mem _ (hCW hz)⟩,hDeriv0 _ (hCW hz)⟩
  obtain ⟨J',O,hJ',_,hJ'₀,hCO,hJO⟩ :=
    generalized_tube_lemma isCompact_singleton hC' hR hRcov
  have hJ₀' : s₀ ∈ J ∩ J' := ⟨hJ₀,hJ'₀ (mem_singleton s₀)⟩
  obtain ⟨r,hr,hR'⟩ := Metric.isOpen_iff.mp (hJ.inter hJ') s₀ hJ₀'
  let A := Ioo (s₀-r) (s₀+r)
  have hAr : A ⊆ J ∩ J' := by
    simpa only [A,Real.ball_eq_Ioo] using hR'
  have hAI : A ⊆ I := fun _ hs => hJI (hAr hs).1
  let D := A ×ˢ (((↑) : ℍ → ℂ) '' U)
  have hD : IsOpen D := isOpen_Ioo.prod (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU)
  have hDD : D ⊆ D₀ := prod_mono hAI (image_mono hUW)
  have hDG : ContDiffOn ℝ (⊤ : ℕ∞) G D := hG.mono hDD
  have hIg : InjOn G D := by
    rintro ⟨s,u⟩ ⟨hs,hu⟩ ⟨t,v⟩ ⟨ht,hv⟩ he
    have hst : s = t := congrArg Prod.fst he
    subst t
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    have hxy : φ s x = φ s y := UpperHalfPlane.coe_injective (by
      simpa only [G,markedTotalPlane,planeExpression_coe] using congrArg Prod.snd he)
    have hxy' := hJInj s (hAr hs).1
      (by exact (show U ⊆ markedSaturation ρ C from iUnion_mono fun _ => image_mono interior_subset) hx)
      (by exact (show U ⊆ markedSaturation ρ C from iUnion_mono fun _ => image_mono interior_subset) hy) hxy
    exact Prod.ext rfl (congrArg (UpperHalfPlane.coe : ℍ → ℂ) hxy')
  have hDF (p : ℝ × ℂ) (hp : p ∈ D) : (fderiv ℝ G p).IsInvertible := by
    obtain ⟨s,u⟩ := p
    obtain ⟨hs,hu⟩ := hp
    obtain ⟨z,hz,rfl⟩ := hu
    obtain ⟨g,x,hx,rfl⟩ := mem_iUnion.mp hz
    have hCx : (x : ℂ) ∈ C' := mem_image_of_mem _ (interior_subset hx)
    have hPair : ((s,(x : ℂ)) : ℝ × ℂ) ∈ J' ×ˢ O := ⟨(hAr hs).2,hCO hCx⟩
    have hRep : (fderiv ℝ G (s,(x : ℂ))).IsInvertible := (hJO hPair).2
    exact markedTotalPlane_deriv_translate hI hW ρ hMove hG hInv hEq
      (hAI hs) (z := x) (hCW (interior_subset hx)) g hRep
  obtain ⟨hImage,invF,hInvSmooth,hInvFrom,hInvTo⟩ := smooth_marked_map_inverse hD hDG hDF hIg
  let ψ (s : ℝ) (z : ℍ) : ℍ :=
    let q := (invF (s,z)).2
    if hq : 0 < q.im then ⟨q,hq⟩ else UpperHalfPlane.I
  have hImageEq : {p : ℝ × ℂ | p.1 ∈ A ∧
      ∃ z ∈ U,(φ p.1 z : ℂ) = p.2} = G '' D := by
    ext ⟨s,z⟩
    constructor
    · rintro ⟨hs,u,hu,he⟩
      refine ⟨(s,u),⟨hs,mem_image_of_mem _ hu⟩,?_⟩
      change (s,planeExpression (φ s) u) = _
      rw [planeExpression_coe]
      exact Prod.ext rfl he
    · rintro ⟨⟨t,w⟩,⟨ht,⟨u,hu,rfl⟩⟩,he⟩
      change (t,planeExpression (φ t) u) = (s,z) at he
      rw [planeExpression_coe] at he
      cases he
      exact ⟨ht,u,hu,rfl⟩
  have hψEq (p : ℝ × ℂ) (hp : p ∈ G '' D) :
      planeExpression (ψ p.1) p.2 = (invF p).2 := by
    rw [← hImageEq] at hp
    obtain ⟨hs,u,hu,he⟩ := hp
    have hEq : p = G (p.1,(u : ℂ)) := by
      change p = (p.1,planeExpression (φ p.1) u)
      rw [planeExpression_coe]
      exact Prod.ext rfl he.symm
    have hInvEq : invF p = (p.1,(u : ℂ)) := by
      conv_lhs => rw [hEq]
      exact hInvFrom _ ⟨hs,mem_image_of_mem _ hu⟩
    have hz : 0 < p.2.im := he ▸ (φ p.1 u).im_pos
    let w : ℍ := ⟨p.2,hz⟩
    change planeExpression (ψ p.1) w = _
    rw [planeExpression_coe]
    have hVpos : 0 < (invF (p.1,w)).2.im := by
      change 0 < (invF p).2.im
      rw [hInvEq]
      exact u.im_pos
    unfold ψ
    rw [dite_eq_left hVpos]
  have hLeft (s : ℝ) (hs : s ∈ A) (z : ℍ) (hz : z ∈ U) : ψ s (φ s z) = z := by
    have hp : (s,↑(φ s z)) ∈ G '' D := by
      rw [←hImageEq]
      exact ⟨hs,z,hz,rfl⟩
    apply UpperHalfPlane.ext
    have hE := hψEq _ hp
    rw [planeExpression_coe] at hE
    have hInvZ : invF (s,↑(φ s z)) = (s,(z : ℂ)) := by
      have he : G (s,(z : ℂ)) = (s,↑(φ s z)) := by
        change (s,planeExpression (φ s) z) = _
        rw [planeExpression_coe]
      rw [← he,hInvFrom _ ⟨hs,mem_image_of_mem _ hz⟩]
    rw [hE,hInvZ]
  refine ⟨⟨r,hr,U,hU,hKU,hUW,hAI,hUInv,ψ,(fun _ hz => hBase _ (hUW hz)),
    hφ.mono hDD, by rwa [hImageEq], ?_,?_⟩⟩
  · change ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => planeExpression (ψ p.1) p.2) _
    rw [hImageEq]
    exact (contDiff_snd.contDiffOn.comp hInvSmooth (mapsTo_univ _ _)).congr hψEq
  · intro s hs
    have hContinuity : Continuous (fun z : U => φ s z.val) := by
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      have hu : MapsTo (fun z : U => (s,(z.val : ℂ))) univ D :=
        fun z _ => ⟨hs,mem_image_of_mem _ z.property⟩
      have hc : Continuous (fun z : U => (s,(z.val : ℂ))) :=
        continuous_const.prodMk (UpperHalfPlane.continuous_coe.comp continuous_subtype_val)
      have hh := ContDiffOn.continuousOn (hφ.mono hDD)
      apply continuousOn_univ.mp
      apply (hh.comp hc.continuousOn hu).congr
      intro z _
      exact (planeExpression_coe _ _).symm
    have hInjective : Injective (fun z : U => φ s z.val) :=
      fun x y he => Subtype.ext (hJInj s (hAr hs).1
        (show x.val ∈ markedSaturation ρ C from (iUnion_mono (fun _ => image_mono interior_subset)) x.property)
        (show y.val ∈ markedSaturation ρ C from (iUnion_mono (fun _ => image_mono interior_subset)) y.property) he)
    have hOpenMap : IsOpenMap (fun z : U => φ s z.val) := by
      intro E hE
      let X := Subtype.val '' E
      have hX : IsOpen X := hU.isOpenEmbedding_subtypeVal.isOpenMap E hE
      have hXU : X ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
      let D' := A ×ˢ (((↑) : ℍ → ℂ) '' X)
      have hSub : D' ⊆ D := prod_mono_right (image_mono hXU)
      have hD' : IsOpen D' := isOpen_Ioo.prod (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hX)
      have hG' := (smooth_marked_map_inverse hD' (hDG.mono hSub)
        (fun p hp => hDF p (hSub hp)) (hIg.mono hSub)).1
      have hImage' : (fun z : U => φ s z.val) '' E =
          (fun z : ℍ => (s,(z : ℂ))) ⁻¹' (G '' D') := by
        ext w
        constructor
        · rintro ⟨x,hx,rfl⟩
          refine ⟨(s,x.val),⟨hs,mem_image_of_mem _ ⟨x,hx,rfl⟩⟩,?_⟩
          change (s,planeExpression (φ s) x.val) = _
          rw [planeExpression_coe]
        · rintro ⟨⟨t,z⟩,⟨ht,⟨y,⟨u,hu,rfl⟩,rfl⟩⟩,he⟩
          have hts : t = s := congrArg Prod.fst he
          subst t
          use u,hu
          apply UpperHalfPlane.coe_injective
          simpa only [G,markedTotalPlane,planeExpression_coe] using congrArg Prod.snd he
      rw [hImage']
      exact hG'.preimage (continuous_const.prodMk UpperHalfPlane.continuous_coe)
    refine ⟨.of_continuous_injective_isOpenMap hContinuity hInjective hOpenMap,
      hLeft s hs,?_,fun g z hz => hEq s (hAI hs) g z (hUW hz)⟩
    rintro z ⟨u,hu,rfl⟩
    rw [hLeft s hs u hu]
    exact ⟨hu,rfl⟩

#print axioms exists_shortInterval_marked_transport

end WP.V5.Stage1.MarkedPantsFamilyProposal
