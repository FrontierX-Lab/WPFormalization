import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialWeakCover

/-! A global weak gradient is CONSTRUCTED on the same actual quotient lift
by the proved countable-open IBP gluing theorem. Original L2 membership and
ALL local-gradient observations are retained. No energy or minmax field is
assumed; the subsequent energy calculation is a separate obligation. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

def actualStarTrialPatchDX (R : F → ℝ) (a : Components Gamma F → ℂ) :
    Components Gamma F ⊕ (F × Gamma) → Plane → ℂ
  | .inl _ => 0
  | .inr (c, gamma) => moebiusWeakGradientX (gamma : SL(2, ℝ))
      (actualStarTrialCollarDX Gamma F hs hd R a c) (actualStarTrialCollarDY Gamma F hs hd R a c)

def actualStarTrialPatchDY (R : F → ℝ) (a : Components Gamma F → ℂ) :
    Components Gamma F ⊕ (F × Gamma) → Plane → ℂ
  | .inl _ => 0
  | .inr (c, gamma) => moebiusWeakGradientY (gamma : SL(2, ℝ))
      (actualStarTrialCollarDX Gamma F hs hd R a c) (actualStarTrialCollarDY Gamma F hs hd R a c)

theorem actualGlobalStarTrial_patch_weak (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (hwidth : ∀ c, R c + 1 ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (a : Components Gamma F → ℂ) (i : Components Gamma F ⊕ (F × Gamma)) :
    WeakGradientOn (actualStarTrialOpenPatch Gamma F R i)
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a))
      (actualStarTrialPatchDX Gamma F hs hd R a i)
      (actualStarTrialPatchDY Gamma F hs hd R a i) := by
  cases i with
  | inl v => exact actualGlobalStarTrial_exterior_component_weak Gamma F hs hd R hR a v
  | inr p =>
    rcases p with ⟨c, gamma⟩
    have hopen : IsOpen (actualStarTrialCollarPatch Gamma F R c) :=
      isOpen_framedOpenSet _ (isOpen_physicalFermiStrip _ _ _)
    have h0 := actualGlobalStarTrial_collar_weak Gamma F hs hd R hR hwidth a c
    have h := actual_moebius_weakGradient_transport (gamma : SL(2, ℝ)) hopen
      (fun _ hx => hx.1) _ _ _ h0
    exact weakGradientOn_congr_function (isOpen_framedOpenSet _ hopen).measurableSet
      (fun x hx => actual_planeLift_deck_invariant Gamma _ gamma⁻¹ hx.1) h

theorem actualGlobalStarTrial_global_weak (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (R : F → ℝ) (hR : ∀ c, 0 < R c)
    (hwidth : ∀ c, R c + 1 ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (a : Components Gamma F → ℂ) :
    ∃ Gx Gy : Plane → ℂ,
      WeakGradientOn upperPlane (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a)) Gx Gy ∧
      MemLp (actualGlobalStarTrial Gamma F hs hd R a) 2 (OrbitSurface.area Gamma) ∧
      ∀ i : Components Gamma F ⊕ (F × Gamma),
        Gx =ᵐ[volume.restrict (actualStarTrialOpenPatch Gamma F R i)]
          actualStarTrialPatchDX Gamma F hs hd R a i ∧
        Gy =ᵐ[volume.restrict (actualStarTrialOpenPatch Gamma F R i)]
          actualStarTrialPatchDY Gamma F hs hd R a i := by
  let := finite_components Gamma F hf hs hd
  obtain ⟨Gx, Gy, hwhole, hlocal⟩ := weakGradientOn_countable_open_glue
    (actualStarTrialOpenPatch Gamma F R) (actualStarTrialOpenPatch_open Gamma F R)
    (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a))
    (actualStarTrialPatchDX Gamma F hs hd R a) (actualStarTrialPatchDY Gamma F hs hd R a)
    (actualGlobalStarTrial_patch_weak Gamma F hs hd R hR hwidth a)
  exact ⟨Gx, Gy, weakGradientOn_mono (actualStarTrialOpenPatch_cover Gamma F R hR) hwhole,
    actualGlobalStarTrial_memLp Gamma F hs hd hf R hR a, hlocal⟩

end WP.V5.Stage1.FermiCollar
