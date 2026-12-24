import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDoubleEnergy
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDoubleSeam
import Papers.WP.Proof.Geometry.ActualFiniteCutEvenBoundaryCollars
import Papers.WP.Proof.Geometry.ActualCallerWeakLift.WeakGradientCountableGlue

/-! Arbitrary weak H¹ functions on the original finite cut extend evenly
to the actual canonical double. The patch cover uses the original lifted
interiors, the literal reflected interiors, and the full physical seam. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge Axial
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "K" => ConnectedComponents B
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "E" => wallEvenSL Γ C z ho
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "fold" => finiteCutEvenRetraction Δ hf F hs hd z hz
local notation "L" => wallLeftMap Γ C z ho
local notation "P" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "A" => canonicalArea Γ C

private theorem actual_double_translate_patch
    (U : OrbitSurface E → ℂ) (Ω : Set Plane) (hΩ : IsOpen Ω) (hΩup : Ω ⊆ upperPlane)
    (gx gy : Plane → ℂ) (hw : WeakGradientOn Ω (planeLift E U) gx gy) (γ : E) :
    WeakGradientOn (framedOpenSet (γ : SL(2, ℝ)) Ω) (planeLift E U)
      (moebiusWeakGradientX (γ : SL(2, ℝ)) gx gy)
      (moebiusWeakGradientY (γ : SL(2, ℝ)) gx gy) := by
  have ht := actual_moebius_weakGradient_transport (γ : SL(2, ℝ)) hΩ hΩup
    (planeLift E U) gx gy hw
  apply weakGradientOn_congr_function (isOpen_framedOpenSet _ hΩ).measurableSet ?_ ht
  intro p hp
  let x : ℍ := ⟨⟨p.1, p.2⟩, hp.1⟩
  change planeLift E U (moebiusPlane (γ : SL(2, ℝ))⁻¹ (x.re, x.im)) =
    planeLift E U (x.re, x.im)
  simp only [moebiusPlane_actual, actual_planeLift_projection]
  exact congrArg U (OrbitSurface.projection_smul E γ⁻¹ x)

/-- The genuine global weak derivative contains the original function's
values on both copies and agrees on all overlapping physical patches. -/
theorem finiteCutEvenExtension_isWeakGradient
    (u : Space Γ C → ℂ) (hu : MemLp u 2 A) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (hE : domainGradientEnergy Γ C gx gy < ⊤) :
    ∃ Gx Gy : Plane → ℂ, IsWeakGradient E (u ∘ fold) Gx Gy := by
  classical
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  by_cases hB : (B).Nonempty
  · letI : Nonempty B := hB.to_subtype
    letI := finite_cut_boundary_components Δ F hs hd z hz
    let i := Classical.choice (exists_wall_of_boundary_nonempty Γ C hi hgeo hB)
    let M := wallFrame C z ho i
    let R := wallRightMap Γ C z ho i
    let r (k : K) := Real.arsinh (1 /
      Real.sinh (finiteCutBoundaryPeriod Δ F hs hd z hz k / 2)) / 2
    have hr (k : K) : 0 < r k := by
      have hPer := finiteCutBoundaryPeriod_pos Δ F hs hd z hz k
      have hpos : 0 < Real.sinh (finiteCutBoundaryPeriod Δ F hs hd z hz k / 2) :=
        Real.sinh_pos_iff.mpr (by positivity)
      dsimp only [r]
      exact div_pos (Real.arsinh_pos_iff.mpr (one_div_pos.mpr hpos)) (by norm_num)
    have hr' (k : K) :
        r k < Real.arsinh (1 / Real.sinh (finiteCutBoundaryPeriod Δ F hs hd z hz k / 2)) := by
      have hp := hr k
      dsimp only [r] at hp ⊢
      linarith
    let U : OrbitSurface E → ℂ := u ∘ fold
    let W : Bool ⊕ K → Set Plane
      | .inl false => planeInterior C
      | .inl true => reflectedOpenSet M (planeInterior C)
      | .inr k => finiteCutEvenSeamPatch Δ F hs hd z hz k (r k)
    have hW (a : Bool ⊕ K) : IsOpen (W a) ∧ W a ⊆ upperPlane := by
      rcases a with (a | k)
      · cases a
        · exact ⟨planeInterior_isOpen C, fun _ hp => hp.1⟩
        · exact ⟨isOpen_reflectedOpenSet M (planeInterior_isOpen C),
            reflectedOpenSet_subset_upper M _⟩
      · exact ⟨finiteCutEvenSeamPatch_isOpen Δ F hs hd z hz k (r k), inter_subset_left⟩
    have hWeak (a : Bool ⊕ K) :
        ∃ X Y : Plane → ℂ, WeakGradientOn (W a) (planeLift E U) X Y := by
      rcases a with (a | k)
      · cases a
        · exact ⟨gx, gy, weakGradientOn_congr_function (planeInterior_isOpen C).measurableSet
            (finiteCutEvenExtension_lift_eq Δ hf F hs hd z hz u).symm hw⟩
        · obtain ⟨X, Y, hWr, _⟩ := actual_frameReflection_weakGradient M
            (planeInterior_isOpen C) (fun _ hp => hp.1)
            (domainPlaneLift Γ C hI u) gx gy hw
          refine ⟨X, Y, weakGradientOn_congr_function (hW (.inl true)).1.measurableSet ?_ hWr⟩
          intro p hp
          let x : ℍ := ⟨⟨p.1, p.2⟩, (hW (.inl true)).2 hp⟩
          have hx := (mem_reflectedOpenSet_coords M (planeInterior C) x).mp hp
          change domainPlaneLift Γ C hI u (frameReflectionPlane M (x.re, x.im)) =
            planeLift E U (x.re, x.im)
          rw [frameReflectionPlane_actual]
          exact (finiteCutEvenExtension_right_lift Δ hf F hs hd z hz i u hx.2).symm
      · exact finiteCutEvenSeamPatch_weakGradient Δ hf F hs hd z hz k (r k)
          (hr k) (hr' k) u hu gx gy hw hE
    have hLocalCover (x : ℍ) :
        ∃ (a : Bool ⊕ K) (y : ℍ), (y.re, y.im) ∈ W a ∧
          OrbitSurface.projection E y = OrbitSurface.projection E x := by
      have hCase : OrbitSurface.projection E x ∈ range L ∪ range R := by
        rw [wallMaps_whole_cover Γ C z ho hi hc hconv hgeo i]
        trivial
      have hSeam (p : Space Γ C) (hp : p ∈ B)
          (hProj : L p = OrbitSurface.projection E x) : ∃ (a : Bool ⊕ K) (y : ℍ),
          (y.re, y.im) ∈ W a ∧ OrbitSurface.projection E y = OrbitSurface.projection E x := by
        have hSeam' : OrbitSurface.projection E x ∈ P '' B := ⟨p, hp, hProj⟩
        rw [← finiteCutEvenBoundaryAxis_whole_seam Δ hf F hs hd z hz] at hSeam'
        obtain ⟨k, y, ⟨t, rfl⟩, he⟩ := mem_iUnion.mp hSeam'
        refine ⟨.inr k, _, finiteCutEvenSeamPatch_mem_axis Δ F hs hd z hz k (hr k) ?_, he⟩
        rw [(finiteCutEvenBoundaryAxis_data Δ F hs hd z hz k).1, ← cutLiftAxis_range]
        exact mem_range_self t
      rcases hCase with ⟨p, hp⟩ | ⟨p, hp⟩
      · obtain ⟨y, rfl⟩ := restrictedProjection_surjective Γ C p
        by_cases hy : y.val ∈ interior C
        · exact ⟨.inl false, y.val, ⟨y.val.im_pos, hy⟩,
            (wallLeftMap_restricted Γ C z ho y).symm.trans hp⟩
        · have hY : restrictedProjection Γ C y ∈ B := by
            change y.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
            rw [preimage_frontier Γ C hi]
            exact ⟨subset_closure y.property, hy⟩
          exact hSeam _ hY hp
      · obtain ⟨y, rfl⟩ := restrictedProjection_surjective Γ C p
        by_cases hy : y.val ∈ interior C
        · let Y := frameReflection M y.val
          refine ⟨.inl true, Y, (mem_reflectedOpenSet_coords M (planeInterior C) Y).mpr ?_, ?_⟩
          · change ((frameReflection M (frameReflection M y.val)).re,
                (frameReflection M (frameReflection M y.val)).im) ∈ planeInterior C
            rw [frameReflection_involutive]
            exact ⟨y.val.im_pos, hy⟩
          · dsimp only [R] at hp
            rw [wallRightMap_restricted, wallReflection, reflectionLift_action] at hp
            exact hp
        · have hY : restrictedProjection Γ C y ∈ B := by
            change y.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
            rw [preimage_frontier Γ C hi]
            exact ⟨subset_closure y.property, hy⟩
          exact hSeam _ hY ((wallMaps_boundary Γ C z ho hi hgeo i _ hY).trans hp)
    let V (p : (Bool ⊕ K) × E) := framedOpenSet (p.2 : SL(2, ℝ)) (W p.1)
    have hV (p : (Bool ⊕ K) × E) : IsOpen (V p) :=
      isOpen_framedOpenSet _ (hW p.1).1
    have hcover : upperPlane ⊆ ⋃ p, V p := by
      intro p hp
      let x : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
      obtain ⟨a, y, hy, hProj⟩ := hLocalCover x
      obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff E y x).mp hProj
      apply mem_iUnion_of_mem (a, γ)
      refine ⟨hp, ?_⟩
      change moebiusPlane (γ : SL(2, ℝ))⁻¹ (x.re, x.im) ∈ W a
      change (γ : SL(2, ℝ)) • y = x at hγ
      rw [moebiusPlane_actual, ← hγ, inv_smul_smul]
      exact hy
    choose X Y hXY using hWeak
    obtain ⟨Gx, Gy, hG, _⟩ := weakGradientOn_countable_open_glue V hV (planeLift E U)
      (fun p => moebiusWeakGradientX (p.2 : SL(2, ℝ)) (X p.1) (Y p.1))
      (fun p => moebiusWeakGradientY (p.2 : SL(2, ℝ)) (X p.1) (Y p.1))
      (fun p => actual_double_translate_patch Δ F z hz U (W p.1)
        (hW p.1).1 (hW p.1).2 (X p.1) (Y p.1) (hXY p.1) p.2)
    exact ⟨Gx, Gy, weakGradientOn_mono hcover hG⟩
  · exact ⟨gx, gy, (finiteCutEvenExtension_weakGradient_empty Δ hf F hs hd z hz
      (not_nonempty_iff_eq_empty.mp hB) u gx gy hw).1⟩

/-- The folded extension is globally square integrable and has genuine
finite weak energy on the same canonical complete surface. -/
theorem finiteCutEvenExtension_h1
    (u : Space Γ C → ℂ) (hu : MemLp u 2 A) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (hE : domainGradientEnergy Γ C gx gy < ⊤) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
    MemLp (u ∘ fold) 2 (OrbitSurface.area E) ∧
      ∃ Gx Gy : Plane → ℂ, IsWeakGradient E (u ∘ fold) Gx Gy ∧
        gradientEnergy E Gx Gy ≤ 2 * domainGradientEnergy Γ C gx gy ∧
        gradientEnergy E Gx Gy < ⊤ := by
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  obtain ⟨Gx, Gy, hG⟩ := finiteCutEvenExtension_isWeakGradient Δ hf F hs hd z hz u hu gx gy hw hE
  have hBound := finiteCutEvenExtension_gradientEnergy_le Δ hf F hs hd z hz u gx gy Gx Gy hw hG
  exact ⟨finiteCutEvenExtension_memLp Δ hf F hs hd z hz u hu, Gx, Gy, hG, hBound,
    hBound.trans_lt (ENNReal.mul_lt_top (by norm_num) hE)⟩

end WP.Geometry.HyperbolicModel.FiniteCut
