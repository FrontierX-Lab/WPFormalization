import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.ActualFramedFermiWeakPullback
import Papers.WP.Proof.Geometry.ActualCallerCutHalf.ActualNativeBoundaryInwardHalf

/-! Every original physical boundary receives the weak pullback of its
SAME caller-domain function, on its internally produced inward half. The
matrix is the original deck translate times its genuine axial frame. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open Axial Axial.Classification

def actualCutLiftFrame (Gamma : Subgroup SL(2, ℝ)) [IsCancelSMul Gamma ℍ]
    (c : Classes.Primitive Gamma) (delta : Gamma) : SL(2, ℝ) :=
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  (delta : SL(2, ℝ)) * conjugator gamma (representedAxis_hyperbolic Gamma u gamma
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm)

theorem actualCutLiftFermiChart_symm_frame (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (delta : Gamma) (p : Plane) :
    (actualCutLiftFermiChart Gamma c delta).symm p =
      actualCutLiftFrame Gamma c delta • fermiPoint p.1 (Classes.length Gamma c * p.2) := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hg := representedAxis_hyperbolic Gamma u gamma hdeck
  have hper : Classes.length Gamma c = translationLength gamma :=
    representedAxis_period_eq Gamma u gamma hdeck
  have hframe : (actualPrimitiveFermiChart Gamma c).symm p =
      conjugator gamma hg • fermiPoint p.1 (Classes.length Gamma c * p.2) := by
    apply (actualPrimitiveFermiChart Gamma c).injective
    rw [Homeomorph.apply_symm_apply]
    change p = axialFermiChart gamma hg _
    rw [hper, axialFermiChart_frame]
  rw [actualCutLiftFermiChart_symm, hframe, ← mul_smul]
  rfl

theorem actual_native_boundary_weak_pullback (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (b : ℝ) (hb : finiteCutBoundaryPeriod Gamma F hs hd z hz k < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (pieceDomain Gamma F z))
      (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) u) gx gy) :
    let i := boundaryComponentLift Gamma F hs hd z hz k
    let A := actualCutLiftFrame Gamma i.val.1.val i.val.2
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
    let R := physicalTrimmingRadius ell b
    let w := (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      (pieceDomain_interior_nonempty Gamma F z hz) u ∘ moebiusPlane A) ∘ fermiPlane ell
    let Gx := framedFermiWeakGradientX A ell gx gy
    let Gy := framedFermiWeakGradientY A ell gx gy
    WeakGradientOn (openCylinder 0 (R + 1)) w Gx Gy ∨
      WeakGradientOn (openCylinder (-(R + 1)) 0) w Gx Gy := by
  let i := boundaryComponentLift Gamma F hs hd z hz k
  let A := actualCutLiftFrame Gamma i.val.1.val i.val.2
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
  let R := physicalTrimmingRadius ell b
  have hell := (finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k).ne'
  have hframe (p : Plane) :
      (actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm p =
        A • fermiPoint p.1 (ell * p.2) :=
    actualCutLiftFermiChart_symm_frame Gamma i.val.1.val i.val.2 p
  obtain hpos | hneg := actual_native_trimmed_half_and_outer_unit
    Gamma F hs hd z hz k b hb hsmall
  · left
    apply actual_domain_fermi_weak_pullback _ _ _ A ell 0 (R + 1) hell ?_ u gx gy hw
    intro p hp
    rw [← hframe, pieceDomain_interior_eq_component Gamma F z hz]
    exact hpos.1 ⟨p, ⟨hp, mem_univ _⟩, rfl⟩
  · right
    apply actual_domain_fermi_weak_pullback _ _ _ A ell (-(R + 1)) 0 hell ?_ u gx gy hw
    intro p hp
    rw [← hframe, pieceDomain_interior_eq_component Gamma F z hz]
    exact hneg.1 ⟨p, ⟨hp, mem_univ _⟩, rfl⟩

end WP.V5.Stage1.FermiCollar
