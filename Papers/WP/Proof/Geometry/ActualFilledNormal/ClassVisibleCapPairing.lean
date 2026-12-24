import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassObservedStockBand
import Papers.WP.Proof.Geometry.ActualFilledNormal.VisibleCapPairing
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.CompactBufferedCaps

/-! All visible original cusp classes in a bounded old window are paired
bijectively on arbitrary-area sources, with their exact stock seam images. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspRelative
open WP.V5.Task2.CriticalMoving

variable (Γ Δ : Subgroup SL(2,ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The same original labels whose real attached disks appear in the
smaller retained window. A closed old tail counts at its seam as well. -/
abbrev VisibleCuspClass (o : ℍ) (W : ℝ) :=
  {j : ParabolicCuspClass Γ //
    (ball (OrbitSurface.projection Γ o) W ∩
      closure (cuspClassRegionAt Γ normInnerCut j)).Nonempty}

/-- Only finitely many complete original cap tails meet a bounded old
window, by local finiteness in the genuine original proper quotient. -/
theorem visible_cuspClass_finite (o : ℍ) (W : ℝ) : Finite (VisibleCuspClass Γ o W) := by
  have hsmall : normInnerCut < (1/4 : ℝ) := normInnerCut_le_outer.trans_lt (by norm_num)
  have h := LocallyFinite.finite_nonempty_inter_compact
    (locallyFinite_deep_cusp_tails Γ hsmall)
    (isCompact_closedBall (OrbitSurface.projection Γ o) W)
  apply Set.Finite.to_subtype
  refine h.subset (fun c hc => ?_)
  obtain ⟨z,hzBall,hzTail⟩ := hc
  exact ⟨z,hzTail,ball_subset_closedBall hzBall⟩

/-- Exact observed image of the old physical seam. It includes every
angle once the old observation radius contains the full retained seam. -/
def observedClassCapSeamImage {o p : ℍ} {r : ℝ}
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (j : ParabolicCuspClass Γ) : Set (FilledPoint Δ) :=
  {q | ∃ z : ball o r,
    oldPoint Γ (OrbitSurface.projection Γ z.val) ∈ groupFilledHeightCircle Γ j actualCapSeamHeight ∧
    oldPoint Δ (quotientBallRead Γ Δ F z) = q}

private theorem disjoint_observedClassCapSeamImage {o p : ℍ} {r : ℝ}
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (j j' : ParabolicCuspClass Γ) (hne : j ≠ j') :
    Disjoint (observedClassCapSeamImage Γ Δ F j) (observedClassCapSeamImage Γ Δ F j') := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨z,hz,hz'⟩ ⟨w,hw,hw'⟩
  have hOut := (oldPoint_isOpenEmbedding Δ).injective (hz'.trans hw'.symm)
  have hF : F (upstairsBallProjection Γ z) = F (upstairsBallProjection Γ w) :=
    Subtype.ext hOut
  have hIn := congrArg Subtype.val (F.injective hF)
  change OrbitSurface.projection Γ z.val = OrbitSurface.projection Γ w.val at hIn
  have hw' : oldPoint Γ (OrbitSurface.projection Γ z.val) ∈
      groupFilledHeightCircle Γ j' actualCapSeamHeight := by rwa [hIn]
  exact Set.disjoint_left.mp (groupFilledHeightCircle_disjoint Γ hne actualCapSeamHeight actualCapSeamHeight_in_stock)
    hz hw'

/-- A visible cap is sent to a visible actual target cap by the larger
old observation. Its complete physical seam image determines that label. -/
theorem observed_class_cap_seam_matches_anchor {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (ho : OrbitSurface.projection Γ o ∈ groupRootDepthCore Γ τ)
    (hη : 0 ≤ η) (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r)
    (j : ParabolicCuspClass Γ) (z : ℍ) (hz : z ∈ ball o W)
    (hTail : OrbitSurface.projection Γ z ∈ closure (cuspClassRegionAt Γ normInnerCut j)) :
    ∃ (k : VisibleCuspClass Δ p W) (L : ℂ ≃ₗᵢ[ℝ] ℂ),
      observedClassCapSeamImage Γ Δ F j = groupFilledHeightCircle Δ k.val actualCapSeamHeight ∧
      (∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
        classStockCuspMap Γ Δ j k.val L '' groupFilledHeightCircle Γ j y = groupFilledHeightCircle Δ k.val y) ∧
      (∃ x : ball o r, x.val = z ∧
        classStockCuspMap Γ Δ j k.val L (oldPoint Γ (OrbitSurface.projection Γ z)) =
          oldPoint Δ (quotientBallRead Γ Δ F x)) ∧
      ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
        |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
        ∀ hpos : 0 < y,
        let a := OrbitSurface.projection Γ (classUnitFrame Γ j • Cusps.upperPoint θ ⟨y,hpos⟩)
        ∃ x : ball o r,
          OrbitSurface.projection Γ x.val = a ∧
          classStockCuspMap Γ Δ j k.val L (oldPoint Γ a) =
            oldPoint Δ (quotientBallRead Γ Δ F x) := by
  obtain ⟨k,L,hLevels,⟨x,hx,hAnchor,hAt⟩,hBand⟩ := old_rooted_ball_recovers_class_stock_band Γ Δ hr F hF
    ho hDeckBudget hSeamBudget z (mem_ball.mp hz).le j hTail
  let x₀ : ball o r := ⟨o,mem_ball_self hr⟩
  have hRoot : quotientBallRead Γ Δ F x₀ = OrbitSurface.projection Δ p :=
    congrArg Subtype.val hF
  have hSmall : quotientBallRead Γ Δ F x ∈ ball (OrbitSurface.projection Δ p) W := by
    have hh := dist_quotientBallRead Γ Δ F x x₀
    rw [hRoot,hx] at hh
    apply mem_ball.mpr
    exact hh.trans_lt ((OrbitSurface.dist_projection_le Γ z o).trans_lt (mem_ball.mp hz))
  let k' : VisibleCuspClass Δ p W := ⟨k,⟨_,hSmall,hAnchor⟩⟩
  refine ⟨k',L,?_,hLevels,⟨x,hx,hAt⟩,hBand⟩
  rw [← hLevels actualCapSeamHeight actualCapSeamHeight_in_stock]
  ext y
  constructor
  · rintro ⟨w,⟨θ,hθ⟩,hy⟩
    obtain ⟨w',hw',hCap⟩ := hBand actualCapSeamHeight.val θ actualCapSeamHeight_in_stock
      (by simpa [actualCapSeamHeight] using hη) actualCapSeamHeight.property
    have hπ : OrbitSurface.projection Γ w'.val = OrbitSurface.projection Γ w.val :=
      (oldPoint_isOpenEmbedding Γ).injective ((congrArg (oldPoint Γ) hw').trans hθ)
    have hRead : quotientBallRead Γ Δ F w' = quotientBallRead Γ Δ F w :=
      congrArg (fun a => (F a).val) (Subtype.ext hπ)
    refine ⟨_,⟨θ,rfl⟩,?_⟩
    exact hCap.trans ((congrArg (oldPoint Δ) hRead).trans hy)
  · rintro ⟨_,⟨θ,rfl⟩,rfl⟩
    obtain ⟨w,hw,hCap⟩ := hBand actualCapSeamHeight.val θ actualCapSeamHeight_in_stock
      (by simpa [actualCapSeamHeight] using hη) actualCapSeamHeight.property
    refine ⟨w,⟨θ,?_⟩,hCap.symm⟩
    exact congrArg (oldPoint Γ) hw.symm

/-- Exact matching from a witness of visibility of the original cap. -/
theorem observed_class_cap_seam_matches_visible {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (ho : OrbitSurface.projection Γ o ∈ groupRootDepthCore Γ τ)
    (hη : 0 ≤ η) (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r)
    (j : VisibleCuspClass Γ o W) :
    ∃ (k : VisibleCuspClass Δ p W) (L : ℂ ≃ₗᵢ[ℝ] ℂ),
      observedClassCapSeamImage Γ Δ F j.val = groupFilledHeightCircle Δ k.val actualCapSeamHeight ∧
      (∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
        classStockCuspMap Γ Δ j.val k.val L '' groupFilledHeightCircle Γ j.val y = groupFilledHeightCircle Δ k.val y) ∧
      ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
        |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
        ∀ hpos : 0 < y,
        let a := OrbitSurface.projection Γ (classUnitFrame Γ j.val • Cusps.upperPoint θ ⟨y,hpos⟩)
        ∃ x : ball o r,
          OrbitSurface.projection Γ x.val = a ∧
          classStockCuspMap Γ Δ j.val k.val L (oldPoint Γ a) =
            oldPoint Δ (quotientBallRead Γ Δ F x) := by
  obtain ⟨q,hq,hTail⟩ := j.property
  rw [← OrbitSurface.image_ball_projection] at hq
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨k,L,hSeam,hLevels,_,hBand⟩ := observed_class_cap_seam_matches_anchor Γ Δ hr F hF
    ho hη hDeckBudget hSeamBudget j.val z hz hTail
  exact ⟨k,L,hSeam,hLevels,hBand⟩

/-- The actual visible caps on the two original surfaces are paired
bijectively, with the existing full physical seam images respected. -/
theorem observed_visible_class_cap_pairing {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (ho : OrbitSurface.projection Γ o ∈ groupRootDepthCore Γ τ)
    (hp : OrbitSurface.projection Δ p ∈ groupRootDepthCore Δ τ)
    (hη : 0 ≤ η) (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r) :
    ∃ f : VisibleCuspClass Γ o W ≃ VisibleCuspClass Δ p W,
      ∀ j, ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ,
        observedClassCapSeamImage Γ Δ F j.val = groupFilledHeightCircle Δ (f j).val actualCapSeamHeight ∧
        (∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
          classStockCuspMap Γ Δ j.val (f j).val L '' groupFilledHeightCircle Γ j.val y =
            groupFilledHeightCircle Δ (f j).val y) ∧
        ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
          |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
          ∀ hpos : 0 < y,
          let a := OrbitSurface.projection Γ (classUnitFrame Γ j.val • Cusps.upperPoint θ ⟨y,hpos⟩)
          ∃ x : ball o r,
            OrbitSurface.projection Γ x.val = a ∧
            classStockCuspMap Γ Δ j.val (f j).val L (oldPoint Γ a) =
              oldPoint Δ (quotientBallRead Γ Δ F x) := by
  classical
  have hF' : F.symm (ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le) =
      ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le :=
    F.symm_apply_eq.mpr hF.symm
  let f (j : VisibleCuspClass Γ o W) := (observed_class_cap_seam_matches_visible Γ Δ hr F hF
    ho hη hDeckBudget hSeamBudget j).choose
  let g (k : VisibleCuspClass Δ p W) := (observed_class_cap_seam_matches_visible Δ Γ hr F.symm hF'
    hp hη hDeckBudget hSeamBudget k).choose
  have hFor (j : VisibleCuspClass Γ o W) := (observed_class_cap_seam_matches_visible Γ Δ hr F hF
    ho hη hDeckBudget hSeamBudget j).choose_spec
  have hBack (k : VisibleCuspClass Δ p W) := (observed_class_cap_seam_matches_visible Δ Γ hr F.symm hF'
    hp hη hDeckBudget hSeamBudget k).choose_spec
  have hf : Function.Injective f := by
    intro j j' hEq
    by_contra hne
    have hdis := disjoint_observedClassCapSeamImage Γ Δ F j.val j'.val (fun h => hne (Subtype.ext h))
    obtain ⟨_,hJ,_⟩ := hFor j
    obtain ⟨_,hJ',_⟩ := hFor j'
    change observedClassCapSeamImage Γ Δ F j.val = groupFilledHeightCircle Δ (f j).val actualCapSeamHeight at hJ
    change observedClassCapSeamImage Γ Δ F j'.val = groupFilledHeightCircle Δ (f j').val actualCapSeamHeight at hJ'
    rw [hJ,hJ',hEq] at hdis
    exact Set.disjoint_left.mp hdis (mem_range_self (0 : ℝ)) (mem_range_self (0 : ℝ))
  have hg : Function.Injective g := by
    intro k k' hEq
    by_contra hne
    have hdis := disjoint_observedClassCapSeamImage Δ Γ F.symm k.val k'.val (fun h => hne (Subtype.ext h))
    obtain ⟨_,hK,_⟩ := hBack k
    obtain ⟨_,hK',_⟩ := hBack k'
    change observedClassCapSeamImage Δ Γ F.symm k.val = groupFilledHeightCircle Γ (g k).val actualCapSeamHeight at hK
    change observedClassCapSeamImage Δ Γ F.symm k'.val = groupFilledHeightCircle Γ (g k').val actualCapSeamHeight at hK'
    rw [hK,hK',hEq] at hdis
    exact Set.disjoint_left.mp hdis (mem_range_self (0 : ℝ)) (mem_range_self (0 : ℝ))
  let : Finite (VisibleCuspClass Γ o W) := visible_cuspClass_finite Γ o W
  have hgf : Function.Surjective (g ∘ f) := Finite.injective_iff_surjective.mp (hg.comp hf)
  have hfOnto : Function.Surjective f := by
    intro k
    obtain ⟨j,hj⟩ := hgf (g k)
    exact ⟨j,hg hj⟩
  exact ⟨Equiv.ofBijective f ⟨hf,hfOnto⟩,hFor⟩

end WP.V5.Spectral.ActualFilledNormal
