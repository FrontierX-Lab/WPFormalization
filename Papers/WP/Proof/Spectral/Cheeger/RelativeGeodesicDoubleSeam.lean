import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDoubleExtension
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNativeReflection
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicReflectedWeakEnergy

/-! Native Fermi patches for the actual folded function on the canonical
double. The right-hand native Fermi coordinates agree with reflection in
the genuine wall of the same original finite-cut chamber. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial WP.V5.Stage1.FermiCollar

private theorem quarterTurn_commutes_vertical (x : ℍ) :
    Classification.quarterTurn • (UpperHalfPlane.J • x) =
      UpperHalfPlane.J • (Classification.quarterTurn • x) := by
  have h (y : ℍ) : ((Classification.quarterTurn • y : ℍ) : ℂ) = -1 / (y : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    norm_num [Classification.quarterTurn]
  apply UpperHalfPlane.ext
  simp only [h, UpperHalfPlane.coe_J_smul, map_div₀, map_neg, map_one, div_neg]

private theorem frameReflection_quarterTurn (P : SL(2, ℝ)) (x : ℍ) :
    frameReflection (P * Classification.quarterTurn) x = frameReflection P x := by
  change (P * Classification.quarterTurn) •
    (UpperHalfPlane.J • ((P * Classification.quarterTurn)⁻¹ • x)) =
      P • (UpperHalfPlane.J • (P⁻¹ • x))
  rw [mul_smul, mul_inv_rev, mul_smul, quarterTurn_commutes_vertical, smul_inv_smul]

/-- A native Fermi frame may orient the seam either way. Both orientations
give the same point reflection as the genuine chosen wall generator. -/
theorem wallReflection_action_of_axis (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) (P : SL(2, ℝ)) (hP : range (conjugateAxis P) = i.val) (x : ℍ) :
    wallReflection C o ho i • x = frameReflection P x := by
  let Q := wallFrame C o ho i
  have hQ := wallFrame_spec C o ho i
  have hn : (P⁻¹ • o).re ≠ 0 := by
    intro h
    exact disjoint_interior_frontier.le_bot
      ⟨ho, i.property.choose_spec.2 (hP ▸ (frame_axis_iff P o).mpr h)⟩
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · let W := P * Classification.quarterTurn
    have haxis : range (conjugateAxis W) = range (conjugateAxis Q) :=
      (WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn P).trans
        (hP.trans hQ.1.symm)
    have hw : 0 < (W⁻¹ • o).re := by
      dsimp only [W]
      rw [mul_inv_rev, mul_smul]
      exact quarterTurn_inv_positive (P⁻¹ • o) hneg
    have he := reflectionLift_frame_independent W Q haxis o hw hQ.2
    calc
      wallReflection C o ho i • x = reflectionLift W • x := by rw [he]; rfl
      _ = frameReflection W x := reflectionLift_action W x
      _ = frameReflection P x := frameReflection_quarterTurn P x
  · rw [wallReflection, ← reflectionLift_frame_independent P Q
      (hP.trans hQ.1.symm) o hpos hQ.2, reflectionLift_action]

private theorem fermiPoint_verticalReflection (r s : ℝ) :
    UpperHalfPlane.J • fermiPoint r s = fermiPoint (-r) s := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_J_smul]
  apply Complex.ext
  · change -(Real.exp s * Real.sinh r / Real.cosh r) =
      Real.exp s * Real.sinh (-r) / Real.cosh (-r)
    rw [Real.sinh_neg, Real.cosh_neg, mul_neg, neg_div]
  · simp only [Complex.neg_im, Complex.conj_im, neg_neg]
    change Real.exp s / Real.cosh r = Real.exp s / Real.cosh (-r)
    rw [Real.cosh_neg]

theorem frameReflection_fermiPoint (P : SL(2, ℝ)) (r s : ℝ) :
    frameReflection P (P • fermiPoint r s) = P • fermiPoint (-r) s := by
  change P • (UpperHalfPlane.J • (P⁻¹ • (P • fermiPoint r s))) =
    P • fermiPoint (-r) s
  rw [inv_smul_smul, fermiPoint_verticalReflection]

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge Axial
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "E" => wallEvenSL Γ C z ho
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "fold" => finiteCutEvenRetraction Δ hf F hs hd z hz
local notation "lift" => boundaryComponentLift Δ F hs hd z hz

private theorem native_axis_frame (k : ConnectedComponents B) :
    axisLift Δ (lift k).val.1.val (lift k).val.2 =
      range (conjugateAxis (actualCutLiftFrame Δ (lift k).val.1.val (lift k).val.2)) := by
  rw [axisLift_eq_normalized]
  rfl

/-- The native symmetric open collar, expressed in the literal Euclidean
coordinates used by the global weak gradient. -/
def finiteCutEvenSeamPatch (k : ConnectedComponents B) (r : ℝ) : Set Plane :=
  framedOpenSet (actualCutLiftFrame Δ (lift k).val.1.val (lift k).val.2)
    (physicalFermiStrip (Classes.length Δ (lift k).val.1.val) (-r) r)

theorem finiteCutEvenSeamPatch_isOpen (k : ConnectedComponents B) (r : ℝ) :
    IsOpen (finiteCutEvenSeamPatch Δ F hs hd z hz k r) :=
  isOpen_framedOpenSet _ (isOpen_physicalFermiStrip _ _ _)

theorem finiteCutEvenSeamPatch_mem_axis (k : ConnectedComponents B) {r : ℝ} (hr : 0 < r)
    {x : ℍ} (hx : x ∈ axisLift Δ (lift k).val.1.val (lift k).val.2) :
    (x.re, x.im) ∈ finiteCutEvenSeamPatch Δ F hs hd z hz k r := by
  let i := lift k
  let ell := Classes.length Δ i.val.1.val
  let M := actualCutLiftFrame Δ i.val.1.val i.val.2
  let e := actualCutLiftFermiChart Δ i.val.1.val i.val.2
  let p := e x
  have hp : p.1 = 0 := (actualCutLiftFermiChart_zero_iff Δ _ _ x).mpr hx
  have hpin : p ∈ openCylinder (-r) r := by
    change -r < p.1 ∧ p.1 < r
    rw [hp]
    exact ⟨neg_lt_zero.mpr hr, hr⟩
  have hxe : x = e.symm p := (e.symm_apply_apply x).symm
  have hchart : e.symm p = M • fermiPoint p.1 (ell * p.2) :=
    actualCutLiftFermiChart_symm_frame Δ _ _ p
  refine ⟨x.im_pos, ?_⟩
  change moebiusPlane M⁻¹ (x.re, x.im) ∈ physicalFermiStrip ell (-r) r
  rw [moebiusPlane_actual, hxe, hchart, inv_smul_smul]
  exact fermiPlane_maps_strip ell (-r) r (Classes.length_pos _ _).ne' hpin

/-- The locally reflected weak function is exactly the fold on this canonical
double seam, so its weak derivatives serve as genuine open-patch derivatives. -/
theorem finiteCutEvenSeamPatch_weakGradient (k : ConnectedComponents B)
    (r : ℝ) (hr : 0 < r)
    (hwidth : r < Real.arsinh (1 / Real.sinh (finiteCutBoundaryPeriod Δ F hs hd z hz k / 2)))
    (u : Space Γ C → ℂ) (hu : MemLp u 2 (canonicalArea Γ C))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (hEnergy : domainGradientEnergy Γ C gx gy < ⊤) :
    ∃ Gx Gy : Plane → ℂ,
      WeakGradientOn (finiteCutEvenSeamPatch Δ F hs hd z hz k r)
        (planeLift E (u ∘ fold)) Gx Gy := by
  classical
  let i := lift k
  let c := i.val.1.val
  let d := i.val.2
  let ell := Classes.length Δ c
  let M := actualCutLiftFrame Δ c d
  let e := actualCutLiftFermiChart Δ c d
  let w := (domainPlaneLift Γ C hI u ∘ moebiusPlane M) ∘ fermiPlane ell
  let fx := cylinderWeakPeriodization (framedFermiWeakGradientX M ell gx gy)
  let fy := cylinderWeakPeriodization (framedFermiWeakGradientY M ell gx gy)
  obtain ⟨pos, hhalf, hglued, _⟩ :=
    actual_native_boundary_weakH1_evenReflection Δ F hs hd z hz k r hr hwidth u hu gx gy hw hEnergy
  let q (p : Plane) : Plane := if pos then if p.1 ≤ 0 then radialReflection p else p
    else if p.1 ≤ 0 then p else radialReflection p
  let U := if pos then cylinderGlue 0 (w ∘ radialReflection) w
    else cylinderGlue 0 w (w ∘ radialReflection)
  let Dx := if pos then cylinderGlue 0 (-(fx ∘ radialReflection)) fx
    else cylinderGlue 0 fx (-(fx ∘ radialReflection))
  let Dy := if pos then cylinderGlue 0 (fy ∘ radialReflection) fy
    else cylinderGlue 0 fy (fy ∘ radialReflection)
  have hWeak : WeakGradientOn (openCylinder (-r) r) U Dx Dy := hglued
  have ht := actual_fermi_weakGradient_transport ell (-r) r
    (Classes.length_pos Δ c).ne' U Dx Dy hWeak
  have hStrip := isOpen_physicalFermiStrip ell (-r) r
  have hTrans := actual_moebius_weakGradient_transport M hStrip inter_subset_left _ _ _ ht
  let I : BoundaryWall C := ⟨axisLift Δ c d, ⟨M, (native_axis_frame Δ F hs hd z hz k).symm,
    i.property⟩⟩
  have hR (p : Plane) : wallReflection C z ho I • e.symm p = e.symm (radialReflection p) := by
    rw [wallReflection_action_of_axis C z ho I M (native_axis_frame Δ F hs hd z hz k).symm,
      actualCutLiftFermiChart_symm_frame, frameReflection_fermiPoint,
      actualCutLiftFermiChart_symm_frame]
    rfl
  have hFront (p : Plane) (hp : p.1 = 0) : e.symm p ∈ C := by
    apply (hc).frontier_subset
    apply i.property
    apply (actualCutLiftFermiChart_zero_iff Δ c d _).mp
    change (e (e.symm p)).1 = 0
    rwa [Homeomorph.apply_symm_apply]
  have hC (p : Plane) (hp : p ∈ openCylinder (-r) r) : e.symm (q p) ∈ C := by
    have hl : -r < p.1 := hp.1
    have hr' : p.1 < r := hp.2
    cases pos
    · change e.symm (if p.1 ≤ 0 then p else radialReflection p) ∈ C
      by_cases h : p.1 ≤ 0
      · rw [ite_eq_left h]
        rcases h.eq_or_lt with hzero | hneg
        · exact hFront p hzero
        · exact interior_subset (hhalf ⟨p, ⟨⟨hl, hneg⟩, mem_univ _⟩, rfl⟩)
      · rw [ite_eq_right h]
        have hpos : 0 < p.1 := lt_of_not_ge h
        exact interior_subset (hhalf ⟨radialReflection p,
          ⟨⟨neg_lt_neg hr', neg_lt_zero.mpr hpos⟩, mem_univ _⟩, rfl⟩)
    · change e.symm (if p.1 ≤ 0 then radialReflection p else p) ∈ C
      by_cases h : p.1 ≤ 0
      · rw [ite_eq_left h]
        rcases h.eq_or_lt with hzero | hneg
        · exact hFront (radialReflection p) (by simp [radialReflection, hzero])
        · exact interior_subset (hhalf ⟨radialReflection p,
            ⟨⟨neg_pos.mpr hneg, neg_lt.mp hl⟩, mem_univ _⟩, rfl⟩)
      · rw [ite_eq_right h]
        exact interior_subset (hhalf ⟨p, ⟨⟨lt_of_not_ge h, hr'⟩, mem_univ _⟩, rfl⟩)
  have hU (p : Plane) : U p = w (q p) := by
    cases pos <;> simp only [U, q, Bool.false_eq_true, ↓reduceIte, cylinderGlue,
      Function.comp_apply] <;> split_ifs <;> rfl
  have hwFold (p : Plane) (hp : p ∈ openCylinder (-r) r) :
      (u ∘ fold) (OrbitSurface.projection E (e.symm p)) = U p := by
    rw [hU]
    have hwEq (s : Plane) : w s = u (projection Γ C (basePoint C hI) (e.symm s)) := by
      change domainPlaneLift Γ C hI u (moebiusPlane M (fermiPlane ell s)) = _
      change domainPlaneLift Γ C hI u
        (moebiusPlane M ((fermiPoint s.1 (ell * s.2)).re, (fermiPoint s.1 (ell * s.2)).im)) = _
      rw [moebiusPlane_actual, domainPlaneLift_coords, actualCutLiftFermiChart_symm_frame]
    rw [hwEq, Function.comp_apply]
    have hpC : e.symm (q p) ∈ C := hC p hp
    have hClass : q p = p ∨ q p = radialReflection p := by
      cases pos <;> simp only [q, Bool.false_eq_true, ↓reduceIte] <;>
        split_ifs <;> simp
    rcases hClass with he | he
    · rw [he] at hpC ⊢
      have hLeft := wallOrbitMap_project Γ C z ho 1
        (wallGeneratedGroup Γ C z ho).one_mem (basePoint C hI) _ hpC
      change wallLeftMap Γ C z ho (projection Γ C (basePoint C hI) (e.symm p)) =
        OrbitSurface.projection E (1 • e.symm p) at hLeft
      rw [one_smul] at hLeft
      rw [← hLeft]
      exact congrArg u (finiteCutEvenRetraction_section Δ hf F hs hd z hz
        (projection Γ C (basePoint C hI) (e.symm p)))
    · rw [he] at hpC ⊢
      have hRight := wallOrbitMap_project Γ C z ho (wallReflection C z ho I)
        (Subgroup.subset_closure (Or.inl ⟨I, rfl⟩)) (basePoint C hI) _ hpC
      change wallRightMap Γ C z ho I (projection Γ C (basePoint C hI)
          (e.symm (radialReflection p))) =
        OrbitSurface.projection E (wallReflection C z ho I • e.symm (radialReflection p)) at hRight
      rw [hR, radialReflection_involution] at hRight
      rw [← hRight, finiteCutEvenRetraction_right Δ hf F hs hd z hz I]
  refine ⟨_, _, weakGradientOn_congr_function
    (finiteCutEvenSeamPatch_isOpen Δ F hs hd z hz k r).measurableSet ?_ hTrans⟩
  intro p hp
  let x : ℍ := ⟨⟨p.1, p.2⟩, hp.1⟩
  let t := physicalFermiInverse ell (moebiusPlane M⁻¹ p)
  have ht' : t ∈ openCylinder (-r) r := hp.2.2
  have hCoord := fermiPlane_physicalFermiInverse ell (Classes.length_pos Δ c).ne'
    (moebiusPlane M⁻¹ p) hp.2.1
  have hxe : e.symm t = x := by
    rw [actualCutLiftFermiChart_symm_frame]
    change M • fermiPoint t.1 (ell * t.2) = x
    have he : fermiPoint t.1 (ell * t.2) = M⁻¹ • x := by
      change (fermiPlane ell t) = moebiusPlane M⁻¹ (x.re, x.im) at hCoord
      rw [moebiusPlane_actual] at hCoord
      exact UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst hCoord) (congrArg Prod.snd hCoord))
    rw [he, smul_inv_smul]
  change U t = planeLift E (u ∘ fold) (x.re, x.im)
  rw [actual_planeLift_projection, ← hxe, hwFold t ht']

end WP.Geometry.HyperbolicModel.FiniteCut
