import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialExterior

/-! Actual local weak gradients of the constructed global trial: the true
harmonic profile on the original framed collar, and zero on each original
component of the exterior. These are proved IBP facts, not trial hypotheses. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open ConvexDomain
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCompactCore
open Axial Axial.Classification Axial.CyclicCoordinates

theorem actual_planeLift_projection (Gamma : Subgroup SL(2, ℝ))
    (u : OrbitSurface Gamma → ℂ) (z : ℍ) :
    planeLift Gamma u (z.re, z.im) = u (OrbitSurface.projection Gamma z) :=
  actual_complex_lift_projection Gamma u z

def actualQuotientOpenLift (Gamma : Subgroup SL(2, ℝ))
    (S : Set (OrbitSurface Gamma)) : Set Plane :=
  planeInterior (OrbitSurface.projection Gamma ⁻¹' S)

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

def actualStarTrialCollarPatch (R : F → ℝ) (c : F) : Set Plane :=
  framedOpenSet (classAxisFrame Gamma c.val)
    (physicalFermiStrip (Classes.length Gamma c.val) (-R c - 1) (R c + 1))

def actualStarTrialCollarDX (R : F → ℝ) (a : Components Gamma F → ℂ) (c : F) : Plane → ℂ :=
  let p := a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)
  let q := a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1)
  moebiusWeakGradientX (classAxisFrame Gamma c.val)
    (fermiWeakGradientX (Classes.length Gamma c.val)
      (clampedComplexHarmonicDX (R c) p q) (clampedComplexHarmonicDY (R c) p q))
    (fermiWeakGradientY (Classes.length Gamma c.val)
      (clampedComplexHarmonicDX (R c) p q) (clampedComplexHarmonicDY (R c) p q))

def actualStarTrialCollarDY (R : F → ℝ) (a : Components Gamma F → ℂ) (c : F) : Plane → ℂ :=
  let p := a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)
  let q := a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1)
  moebiusWeakGradientY (classAxisFrame Gamma c.val)
    (fermiWeakGradientX (Classes.length Gamma c.val)
      (clampedComplexHarmonicDX (R c) p q) (clampedComplexHarmonicDY (R c) p q))
    (fermiWeakGradientY (Classes.length Gamma c.val)
      (clampedComplexHarmonicDX (R c) p q) (clampedComplexHarmonicDY (R c) p q))

theorem actualGlobalStarTrial_collar_weak (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (hwidth : ∀ c, R c + 1 ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (a : Components Gamma F → ℂ) (c : F) :
    WeakGradientOn (actualStarTrialCollarPatch Gamma F R c)
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a))
      (actualStarTrialCollarDX Gamma F hs hd R a c)
      (actualStarTrialCollarDY Gamma F hs hd R a c) := by
  let p := a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1)
  let q := a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1)
  have hframe : classAxisFrame Gamma c.val =
      conjugator (classDeck Gamma c.val) (classDeck_hyperbolic Gamma c.val) := rfl
  have h := actualCyclicHarmonicTrial_weak (classDeck Gamma c.val)
    (classDeck_hyperbolic Gamma c.val) (R c) (hR c) p q
  have heq : EqOn
      (planeLift (Subgroup.zpowers (classDeck Gamma c.val))
        (actualCyclicHarmonicTrial (classDeck Gamma c.val)
          (classDeck_hyperbolic Gamma c.val) (R c) p q))
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a))
      (actualStarTrialCollarPatch Gamma F R c) := by
    intro x hx
    let z : ℍ := ⟨⟨x.1, x.2⟩, hx.1⟩
    have hzcoords : (z.re, z.im) = x := rfl
    let v := actualPrimitiveFermiChart Gamma c.val z
    have hv : v ∈ openCylinder (-R c - 1) (R c + 1) := by
      have hx0 := hx.2.2
      change physicalFermiInverse (Classes.length Gamma c.val)
        (moebiusPlane (classAxisFrame Gamma c.val)⁻¹ x) ∈ openCylinder _ _ at hx0
      change axialFermiChart (classDeck Gamma c.val) (classDeck_hyperbolic Gamma c.val) z ∈ _
      rw [axialFermiChart_plane, original_class_deck_length, hzcoords]
      simpa only [hframe] using hx0
    have hrad : |v.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)) :=
      (abs_lt.mpr ⟨by linarith [hv.1], hv.2⟩).trans_le (hwidth c)
    have hg := actualGlobalStarTrial_primitive_frame Gamma F hs hd R a c v hrad
    dsimp only [v] at hg
    rw [Homeomorph.symm_apply_apply] at hg
    change planeLift _ _ (z.re, z.im) = planeLift Gamma _ (z.re, z.im)
    rw [actual_planeLift_projection, actual_planeLift_projection]
    change clampedComplexHarmonic (R c) p q (axialFermiChart _ _ z) = _
    exact hg.symm
  have hopen : IsOpen (actualStarTrialCollarPatch Gamma F R c) :=
    isOpen_framedOpenSet _ (isOpen_physicalFermiStrip _ _ _)
  have h0 : WeakGradientOn (actualStarTrialCollarPatch Gamma F R c)
      (planeLift (Subgroup.zpowers (classDeck Gamma c.val))
        (actualCyclicHarmonicTrial (classDeck Gamma c.val)
          (classDeck_hyperbolic Gamma c.val) (R c) p q))
      (actualStarTrialCollarDX Gamma F hs hd R a c)
      (actualStarTrialCollarDY Gamma F hs hd R a c) := by
    simpa only [actualStarTrialCollarPatch, actualStarTrialCollarDX, actualStarTrialCollarDY,
      original_class_deck_length, hframe, p, q] using h
  exact weakGradientOn_congr_function hopen.measurableSet heq h0

theorem actualGlobalStarTrial_exterior_component_weak (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (a : Components Gamma F → ℂ) (v : Components Gamma F) :
    WeakGradientOn (actualQuotientOpenLift Gamma
      (componentImage Gamma F v ∩ actualStarTrialExterior Gamma F R))
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a)) 0 0 := by
  let S := componentImage Gamma F v ∩ actualStarTrialExterior Gamma F R
  have hS : IsOpen S := (componentImage_open Gamma F v).inter
    (actualStarTrialExterior_open Gamma F R)
  have hopen : IsOpen (actualQuotientOpenLift Gamma S) := planeInterior_isOpen _
  have hconst := weakGradientOn_of_C1 hopen (fun _ : Plane => a v) contDiff_const.contDiffOn
  have heq : EqOn (fun _ : Plane => a v)
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a))
        (actualQuotientOpenLift Gamma S) := by
    intro x hx
    obtain ⟨hupper, hz⟩ := hx
    let z : ℍ := ⟨⟨x.1, x.2⟩, hupper⟩
    have hmem0 : z ∈ OrbitSurface.projection Gamma ⁻¹' S := interior_subset hz
    have hmem : OrbitSurface.projection Gamma z ∈ S := hmem0
    change a v = planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a) (z.re, z.im)
    rw [actual_planeLift_projection,
      actualGlobalStarTrial_on_exterior Gamma F hs hd R hR a _ hmem.2,
      actualCoreBaseline_on_component Gamma F a v _ hmem.1]
  have h := weakGradientOn_congr_function hopen.measurableSet heq hconst
  have hzero (w : Plane) : (fun x : Plane => fderiv ℝ (fun _ : Plane => a v) x w) = 0 := by
    funext x
    simp
  rw [hzero (1, 0), hzero (0, 1)] at h
  exact h

end WP.V5.Stage1.FermiCollar
