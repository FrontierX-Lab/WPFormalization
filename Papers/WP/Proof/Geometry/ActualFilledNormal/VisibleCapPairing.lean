import Papers.WP.Proof.Geometry.ActualFilledNormal.OldVisibleStockOverlap

/-! All original caps seen in a smaller old window are paired bijectively
by the same original old map, through their actual physical seams. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.PlanarCutoffs WP.V5.Task2.CriticalMoving

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance pairingFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance pairingFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance pairingSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance pairingSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- The same original labels whose real attached disks appear in the
smaller retained window. A closed old tail counts at its seam as well. -/
abbrev VisibleCuspLabel (o : ℍ) (W : ℝ) :=
  {j : Fin C.atlas.count //
    (ball (OrbitSurface.projection C.lift.group o) W ∩
      closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))).Nonempty}

def actualCapSeamHeight : {y : ℝ // 0 < y} :=
  ⟨uniformHeight normInnerCut,uniform_height_pos _ normInnerCut_pos⟩

theorem actualCapSeamHeight_in_stock : uniformHeight fillCut < actualCapSeamHeight.val := by
  unfold actualCapSeamHeight uniformHeight
  apply one_div_lt_one_div_of_lt
  · positivity [Real.sinh_pos_iff.mpr normInnerCut_pos]
  · exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr normInnerCut_lt_fillCut) (by norm_num)

/-- Exact observed image of the old physical seam. It includes every
angle once the old observation radius contains the full retained seam. -/
def observedCapSeamImage {o p : ℍ} {r : ℝ}
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (j : Fin C.atlas.count) : Set (FilledPoint D.lift.group) :=
  {q | ∃ z : ball o r,
    oldPoint C.lift.group (OrbitSurface.projection C.lift.group z.val) ∈ filledHeightCircle C j actualCapSeamHeight ∧
    oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F z) = q}

private theorem disjoint_observedCapSeamImage {o p : ℍ} {r : ℝ}
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (j j' : Fin C.atlas.count) (hne : j ≠ j') :
    Disjoint (observedCapSeamImage C D F j) (observedCapSeamImage C D F j') := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨z,hz,hz'⟩ ⟨w,hw,hw'⟩
  have hOut := (oldPoint_isOpenEmbedding D.lift.group).injective (hz'.trans hw'.symm)
  have hF : F (upstairsBallProjection C.lift.group z) = F (upstairsBallProjection C.lift.group w) :=
    Subtype.ext hOut
  have hIn := congrArg Subtype.val (F.injective hF)
  change OrbitSurface.projection C.lift.group z.val = OrbitSurface.projection C.lift.group w.val at hIn
  have hw' : oldPoint C.lift.group (OrbitSurface.projection C.lift.group z.val) ∈
      filledHeightCircle C j' actualCapSeamHeight := by rwa [hIn]
  exact Set.disjoint_left.mp (filledHeightCircle_disjoint C j j' hne actualCapSeamHeight actualCapSeamHeight_in_stock)
    hz hw'

/-- A visible cap is sent to a visible actual target cap by the larger
old observation. Its complete physical seam image determines that label. -/
theorem observed_cap_seam_matches_anchor {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (ho : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hη : 0 ≤ η) (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r)
    (j : Fin C.atlas.count) (z : ℍ) (hz : z ∈ ball o W)
    (hTail : OrbitSurface.projection C.lift.group z ∈ closure (cuspRegion C.lift.group normInnerCut
      (C.atlas.generator j))) :
    ∃ (k : VisibleCuspLabel D p W) (L : ℂ ≃ₗᵢ[ℝ] ℂ),
      observedCapSeamImage C D F j = filledHeightCircle D k.val actualCapSeamHeight ∧
      (∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
        actualStockCuspMap C D j k.val L '' filledHeightCircle C j y = filledHeightCircle D k.val y) ∧
      (∃ x : ball o r, x.val = z ∧
        actualStockCuspMap C D j k.val L (oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)) =
          oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x)) ∧
      ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
        |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
        ∀ hpos : 0 < y,
        let a := OrbitSurface.projection C.lift.group (C.atlas.scaling j • Cusps.upperPoint θ ⟨y,hpos⟩)
        ∃ x : ball o r,
          OrbitSurface.projection C.lift.group x.val = a ∧
          actualStockCuspMap C D j k.val L (oldPoint C.lift.group a) =
            oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x) := by
  obtain ⟨k,L,hLevels,⟨x,hx,hAnchor,hAt⟩,hBand⟩ := old_rooted_ball_recovers_cap_seam_and_levels C D hr F hF
    ho hDeckBudget hSeamBudget z (mem_ball.mp hz).le j hTail
  let x₀ : ball o r := ⟨o,mem_ball_self hr⟩
  have hRoot : quotientBallRead C.lift.group D.lift.group F x₀ = OrbitSurface.projection D.lift.group p :=
    congrArg Subtype.val hF
  have hSmall : quotientBallRead C.lift.group D.lift.group F x ∈ ball (OrbitSurface.projection D.lift.group p) W := by
    have hh := dist_quotientBallRead C.lift.group D.lift.group F x x₀
    rw [hRoot,hx] at hh
    apply mem_ball.mpr
    exact hh.trans_lt ((OrbitSurface.dist_projection_le C.lift.group z o).trans_lt (mem_ball.mp hz))
  let k' : VisibleCuspLabel D p W := ⟨k,⟨_,hSmall,hAnchor⟩⟩
  refine ⟨k',L,?_,hLevels,⟨x,hx,hAt⟩,hBand⟩
  rw [← hLevels actualCapSeamHeight actualCapSeamHeight_in_stock]
  ext y
  constructor
  · rintro ⟨w,⟨θ,hθ⟩,hy⟩
    obtain ⟨w',hw',hCap⟩ := hBand actualCapSeamHeight.val θ actualCapSeamHeight_in_stock
      (by simpa [actualCapSeamHeight] using hη) actualCapSeamHeight.property
    have hπ : OrbitSurface.projection C.lift.group w'.val = OrbitSurface.projection C.lift.group w.val :=
      (oldPoint_isOpenEmbedding C.lift.group).injective ((congrArg (oldPoint C.lift.group) hw').trans hθ)
    have hRead : quotientBallRead C.lift.group D.lift.group F w' = quotientBallRead C.lift.group D.lift.group F w :=
      congrArg (fun a => (F a).val) (Subtype.ext hπ)
    refine ⟨_,⟨θ,rfl⟩,?_⟩
    exact hCap.trans ((congrArg (oldPoint D.lift.group) hRead).trans hy)
  · rintro ⟨_,⟨θ,rfl⟩,rfl⟩
    obtain ⟨w,hw,hCap⟩ := hBand actualCapSeamHeight.val θ actualCapSeamHeight_in_stock
      (by simpa [actualCapSeamHeight] using hη) actualCapSeamHeight.property
    refine ⟨w,⟨θ,?_⟩,hCap.symm⟩
    exact congrArg (oldPoint C.lift.group) hw.symm

/-- Exact matching from a witness of visibility of the original cap. -/
theorem observed_cap_seam_matches_visible_label {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (ho : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hη : 0 ≤ η) (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r)
    (j : VisibleCuspLabel C o W) :
    ∃ (k : VisibleCuspLabel D p W) (L : ℂ ≃ₗᵢ[ℝ] ℂ),
      observedCapSeamImage C D F j.val = filledHeightCircle D k.val actualCapSeamHeight ∧
      (∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
        actualStockCuspMap C D j.val k.val L '' filledHeightCircle C j.val y = filledHeightCircle D k.val y) ∧
      ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
        |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
        ∀ hpos : 0 < y,
        let a := OrbitSurface.projection C.lift.group (C.atlas.scaling j.val • Cusps.upperPoint θ ⟨y,hpos⟩)
        ∃ x : ball o r,
          OrbitSurface.projection C.lift.group x.val = a ∧
          actualStockCuspMap C D j.val k.val L (oldPoint C.lift.group a) =
            oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x) := by
  obtain ⟨q,hq,hTail⟩ := j.property
  rw [← OrbitSurface.image_ball_projection] at hq
  obtain ⟨z,hz,rfl⟩ := hq
  obtain ⟨k,L,hSeam,hLevels,_,hBand⟩ := observed_cap_seam_matches_anchor C D hr F hF
    ho hη hDeckBudget hSeamBudget j.val z hz hTail
  exact ⟨k,L,hSeam,hLevels,hBand⟩

/-- The actual visible caps on the two original surfaces are paired
bijectively, with the existing full physical seam images respected. -/
theorem observed_visible_cap_pairing_with_levels {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (ho : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hp : OrbitSurface.projection D.lift.group p ∈ rootDepthCore D τ)
    (hη : 0 ≤ η) (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r) :
    ∃ f : VisibleCuspLabel C o W ≃ VisibleCuspLabel D p W,
      ∀ j, ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ,
        observedCapSeamImage C D F j.val = filledHeightCircle D (f j).val actualCapSeamHeight ∧
        (∀ y : {y : ℝ // 0 < y}, uniformHeight fillCut < y.val →
          actualStockCuspMap C D j.val (f j).val L '' filledHeightCircle C j.val y =
            filledHeightCircle D (f j).val y) ∧
        ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
          |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
          ∀ hpos : 0 < y,
          let a := OrbitSurface.projection C.lift.group (C.atlas.scaling j.val • Cusps.upperPoint θ ⟨y,hpos⟩)
          ∃ x : ball o r,
            OrbitSurface.projection C.lift.group x.val = a ∧
            actualStockCuspMap C D j.val (f j).val L (oldPoint C.lift.group a) =
              oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x) := by
  classical
  have hF' : F.symm (ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le) =
      ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le :=
    F.symm_apply_eq.mpr hF.symm
  let f (j : VisibleCuspLabel C o W) := (observed_cap_seam_matches_visible_label C D hr F hF
    ho hη hDeckBudget hSeamBudget j).choose
  let g (k : VisibleCuspLabel D p W) := (observed_cap_seam_matches_visible_label D C hr F.symm hF'
    hp hη hDeckBudget hSeamBudget k).choose
  have hFor (j : VisibleCuspLabel C o W) := (observed_cap_seam_matches_visible_label C D hr F hF
    ho hη hDeckBudget hSeamBudget j).choose_spec
  have hBack (k : VisibleCuspLabel D p W) := (observed_cap_seam_matches_visible_label D C hr F.symm hF'
    hp hη hDeckBudget hSeamBudget k).choose_spec
  have hf : Function.Injective f := by
    intro j j' hEq
    by_contra hne
    have hdis := disjoint_observedCapSeamImage C D F j.val j'.val (fun h => hne (Subtype.ext h))
    obtain ⟨_,hJ,_⟩ := hFor j
    obtain ⟨_,hJ',_⟩ := hFor j'
    change observedCapSeamImage C D F j.val = filledHeightCircle D (f j).val actualCapSeamHeight at hJ
    change observedCapSeamImage C D F j'.val = filledHeightCircle D (f j').val actualCapSeamHeight at hJ'
    rw [hJ,hJ',hEq] at hdis
    exact Set.disjoint_left.mp hdis (mem_range_self (0 : ℝ)) (mem_range_self (0 : ℝ))
  have hg : Function.Injective g := by
    intro k k' hEq
    by_contra hne
    have hdis := disjoint_observedCapSeamImage D C F.symm k.val k'.val (fun h => hne (Subtype.ext h))
    obtain ⟨_,hK,_⟩ := hBack k
    obtain ⟨_,hK',_⟩ := hBack k'
    change observedCapSeamImage D C F.symm k.val = filledHeightCircle C (g k).val actualCapSeamHeight at hK
    change observedCapSeamImage D C F.symm k'.val = filledHeightCircle C (g k').val actualCapSeamHeight at hK'
    rw [hK,hK',hEq] at hdis
    exact Set.disjoint_left.mp hdis (mem_range_self (0 : ℝ)) (mem_range_self (0 : ℝ))
  have hgf : Function.Surjective (g ∘ f) := Finite.injective_iff_surjective.mp (hg.comp hf)
  have hfOnto : Function.Surjective f := by
    intro k
    obtain ⟨j,hj⟩ := hgf (g k)
    exact ⟨j,hg hj⟩
  exact ⟨Equiv.ofBijective f ⟨hf,hfOnto⟩,hFor⟩

/-- A visible-cap pairing with its original seam and observed band. -/
theorem observed_visible_cap_pairing {o p : ℍ} {r W τ η : ℝ} (hr : 0 < r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le)
    (ho : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hp : OrbitSurface.projection D.lift.group p ∈ rootDepthCore D τ)
    (hη : 0 ≤ η) (hDeckBudget : W + normInnerCut < r)
    (hSeamBudget : 2*W + τ + η + capCircumference * Real.exp η < r) :
    ∃ f : VisibleCuspLabel C o W ≃ VisibleCuspLabel D p W,
      ∀ j, ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ,
        observedCapSeamImage C D F j.val = filledHeightCircle D (f j).val actualCapSeamHeight ∧
        ∀ (y θ : ℝ) (_hy : uniformHeight fillCut < y),
          |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η →
          ∀ hpos : 0 < y,
          let a := OrbitSurface.projection C.lift.group (C.atlas.scaling j.val • Cusps.upperPoint θ ⟨y,hpos⟩)
          ∃ x : ball o r,
            OrbitSurface.projection C.lift.group x.val = a ∧
            actualStockCuspMap C D j.val (f j).val L (oldPoint C.lift.group a) =
              oldPoint D.lift.group (quotientBallRead C.lift.group D.lift.group F x) := by
  obtain ⟨f,hF'⟩ := observed_visible_cap_pairing_with_levels C D hr F hF ho hp hη hDeckBudget hSeamBudget
  refine ⟨f,fun j => ?_⟩
  obtain ⟨L,hSeam,_,hBand⟩ := hF' j
  exact ⟨L,hSeam,hBand⟩

end WP.V5.Spectral.ActualFilledNormal
