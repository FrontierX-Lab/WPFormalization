import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicEvenReflection
import Papers.WP.Proof.Geometry.ActualCallerCutHalf.ActualNativeBoundaryInwardHalf
import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.ActualChildDomainH1Trace

/-! Even weak-H¹ continuation across each original physical boundary seam of
a finite cut. The inward side, trace and period come from the actual cut. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

private theorem evenCylinder_weakGradient_from_traces (R : ℝ) (hR : 0 < R)
    (pos : Bool) (u gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces (if pos then 0 else -R) (if pos then R else 0)
      u gx gy qL qR) :
    let v := u ∘ radialReflection
    let Gx := -(gx ∘ radialReflection)
    let Gy := gy ∘ radialReflection
    let U := if pos then cylinderGlue 0 v u else cylinderGlue 0 u v
    let Dx := if pos then cylinderGlue 0 Gx gx else cylinderGlue 0 gx Gx
    let Dy := if pos then cylinderGlue 0 Gy gy else cylinderGlue 0 gy Gy
    WeakGradientOn (openCylinder (-R) R) U Dx Dy := by
  have hNeg := neg_lt_zero.mpr hR
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
    have hr := radialReflection_hasCylinderH1Traces ht
    simp only [neg_zero, neg_neg] at hr
    exact ApprovedClassical.cylinder_h1_completion_gluing.2 (-R) 0 R hNeg hR
      _ _ _ _ _ _ _ _ _ _ ht hr (EventuallyEq.refl _ _)
  · simp only [↓reduceIte] at ht ⊢
    have hr := radialReflection_hasCylinderH1Traces ht
    simp only [neg_zero] at hr
    exact ApprovedClassical.cylinder_h1_completion_gluing.2 (-R) 0 R hNeg hR
      _ _ _ _ _ _ _ _ _ _ hr ht (EventuallyEq.refl _ _)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (k : ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)))

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "A" => canonicalArea Γ C

/-- The literal even continuation of any original finite-cut weak H¹ function
in a genuine native collar. The weak derivatives are the reflected
periodizations of the actual pullback; both inward orientations are covered. -/
theorem actual_native_boundary_weakH1_evenReflection
    (R : ℝ) (hR : 0 < R)
    (hwidth : R < Real.arsinh (1 / Real.sinh (finiteCutBoundaryPeriod Δ F hs hd z hz k / 2)))
    (u : Space Γ C → ℂ) (hu : MemLp u 2 A) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (hE : domainGradientEnergy Γ C gx gy < ⊤) :
    let i := boundaryComponentLift Δ F hs hd z hz k
    let e := actualCutLiftFermiChart Δ i.val.1.val i.val.2
    let frame := actualCutLiftFrame Δ i.val.1.val i.val.2
    let ell := Classes.length Δ i.val.1.val
    let w := (domainPlaneLift Γ C hI u ∘ moebiusPlane frame) ∘ fermiPlane ell
    let Gx := framedFermiWeakGradientX frame ell gx gy
    let Gy := framedFermiWeakGradientY frame ell gx gy
    let fx := cylinderWeakPeriodization Gx
    let fy := cylinderWeakPeriodization Gy
    ∃ pos : Bool,
      let lo := if pos then 0 else -R
      let hi := if pos then R else 0
      let U := if pos then cylinderGlue 0 (w ∘ radialReflection) w
        else cylinderGlue 0 w (w ∘ radialReflection)
      let Dx := if pos then cylinderGlue 0 (-(fx ∘ radialReflection)) fx
        else cylinderGlue 0 fx (-(fx ∘ radialReflection))
      let Dy := if pos then cylinderGlue 0 (fy ∘ radialReflection) fy
        else cylinderGlue 0 fy (fy ∘ radialReflection)
      (e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ interior C) ∧
      WeakGradientOn (openCylinder (-R) R) U Dx Dy ∧
      (∀ p, p ∈ openCylinder lo hi → U p = w p) ∧
      fx =ᵐ[volume.restrict (openCylinder lo hi)] Gx ∧
      fy =ᵐ[volume.restrict (openCylinder lo hi)] Gy := by
  let i := boundaryComponentLift Δ F hs hd z hz k
  let e := actualCutLiftFermiChart Δ i.val.1.val i.val.2
  let w := Real.arsinh (1 / Real.sinh (finiteCutBoundaryPeriod Δ F hs hd z hz k / 2))
  have hpoint (p : Plane) (hp : |p.1| < R) (hp0 : p.1 ≠ 0) :
      e.symm p ∈ cutOpen Δ F := by
    rw [actualCutLiftFermiChart_symm]
    apply (cutOpen_invariant Δ F i.val.2 _).mpr
    exact actual_class_collar_side_mem_cutOpen Δ F hs hd i.val.1.val i.val.1.property p
      (hp.trans hwidth) hp0
  have hboth (pos : Bool)
      (hside : e.symm '' (Ioo (if pos then 0 else -R) (if pos then R else 0)
        ×ˢ (univ : Set ℝ)) ⊆ interior C) :
      ∃ qL qR : ℝ → ℂ,
        let frame := actualCutLiftFrame Δ i.val.1.val i.val.2
        let ell := Classes.length Δ i.val.1.val
        let uF := (domainPlaneLift Γ C hI u ∘ moebiusPlane frame) ∘ fermiPlane ell
        let Gx := framedFermiWeakGradientX frame ell gx gy
        let Gy := framedFermiWeakGradientY frame ell gx gy
        let lo := if pos then 0 else -R
        let hi := if pos then R else 0
        hasCylinderH1Traces lo hi uF (cylinderWeakPeriodization Gx)
          (cylinderWeakPeriodization Gy) qL qR ∧
        cylinderWeakPeriodization Gx =ᵐ[volume.restrict (openCylinder lo hi)] Gx ∧
        cylinderWeakPeriodization Gy =ᵐ[volume.restrict (openCylinder lo hi)] Gy := by
    let lo := if pos then 0 else -R
    let hi := if pos then R else 0
    have hlh : lo < hi := by cases pos <;> simp [lo, hi, hR]
    have hWidth (r : ℝ) (hr : r ∈ Icc lo hi) : |r| < w := by
      apply lt_of_le_of_lt _ hwidth
      cases pos
      · have hL : -R ≤ r := hr.1
        have hU : r ≤ 0 := hr.2
        rw [abs_of_nonpos hU]
        linarith
      · have hL : 0 ≤ r := hr.1
        have hU : r ≤ R := hr.2
        rwa [abs_of_nonneg hL]
    obtain ⟨qL, qR, ht, haX, haY, _⟩ :=
      actual_child_domain_H1_traces Δ F hs hd z hz i.val.1.val i.val.1.property
        i.val.2 i.property C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
        hI lo hi hlh hside hWidth u hu gx gy hw hE
    exact ⟨qL, qR, ht, haX, haY⟩
  rcases actual_native_boundary_inward_half Δ F hs hd z hz k R hR hwidth.le with
    ⟨_, hhalf⟩ | ⟨_, hhalf⟩
  · have hin : e.symm '' (Ioo 0 R ×ˢ (univ : Set ℝ)) ⊆ interior C := by
      rintro p ⟨q, hq, rfl⟩
      rw [pieceDomain_interior_eq_component Δ F z hz, ← pieceDomain_inter_cutOpen Δ F z hz]
      have hq0 : 0 < q.1 := hq.1.1
      exact ⟨hhalf ⟨q, ⟨⟨hq0.le, hq.1.2.le⟩, mem_univ _⟩, rfl⟩,
        hpoint q (by rw [abs_of_pos hq0]; exact hq.1.2) hq0.ne'⟩
    obtain ⟨qL, qR, ht, haX, haY⟩ := hboth true hin
    refine ⟨true, hin, evenCylinder_weakGradient_from_traces R hR true _ _ _ qL qR ht,
      fun p hp => ?_, haX, haY⟩
    exact ite_eq_right (not_le.mpr hp.1)
  · have hin : e.symm '' (Ioo (-R) 0 ×ˢ (univ : Set ℝ)) ⊆ interior C := by
      rintro p ⟨q, hq, rfl⟩
      rw [pieceDomain_interior_eq_component Δ F z hz, ← pieceDomain_inter_cutOpen Δ F z hz]
      have hq0 : q.1 < 0 := hq.1.2
      exact ⟨hhalf ⟨q, ⟨⟨hq.1.1.le, hq0.le⟩, mem_univ _⟩, rfl⟩,
        hpoint q (by rw [abs_of_neg hq0]; linarith [hq.1.1]) hq0.ne⟩
    obtain ⟨qL, qR, ht, haX, haY⟩ := hboth false hin
    refine ⟨false, hin, evenCylinder_weakGradient_from_traces R hR false _ _ _ qL qR ht,
      fun p hp => ?_, haX, haY⟩
    exact ite_eq_left hp.2.le

end WP.V5.Stage1.FermiCollar
