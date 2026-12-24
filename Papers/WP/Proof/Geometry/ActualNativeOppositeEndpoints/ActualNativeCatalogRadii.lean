import Papers.WP.Proof.Geometry.ActualNativeOppositeEndpoints.ActualRadialSideSignature

/-! The catalog Bool genuinely selects the actual inward radial half. The
global side equivalence therefore gives the two opposite endpoints of each
original primitive cut, including a nonseparating edge's distinct incidences. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open MarkedCut

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)

include hs hd

theorem actual_native_inward_radius_eq_catalog
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (lo hi R r : ℝ) (hR : 0 < R)
    (hside : (lo = R ∧ hi = R + 1 ∧ r = R) ∨
      (lo = -(R + 1) ∧ hi = -R ∧ r = -R))
    (hband : (actualCutLiftFermiChart Gamma
        (boundaryComponentLift Gamma F hs hd z hz k).val.1.val
        (boundaryComponentLift Gamma F hs hd z hz k).val.2).symm ''
      (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ interior (pieceDomain Gamma F z)) :
    r = if (finiteCutSideEmbedding Gamma F hs hd z hz k).2 then -R else R :=
  actual_inward_band_catalog_sign Gamma F z hz _
    (boundaryComponentLift Gamma F hs hd z hz k).val.1.property _ lo hi R r hR hside hband

/-- A true inward radius, tied to the original side catalog. -/
def actualNativeCatalogRadius (b : ℝ)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))) : ℝ :=
  if (finiteCutSideEmbedding Gamma F hs hd z hz k).2 then
    -physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b
  else physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b

theorem actual_native_catalog_outer_band (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z))) :
    let lift := boundaryComponentLift Gamma F hs hd z hz k
    let e := actualCutLiftFermiChart Gamma lift.val.1.val lift.val.2
    let R := physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b
    if (finiteCutSideEmbedding Gamma F hs hd z hz k).2 then
      e.symm '' (Ioo (-(R + 1)) (-R) ×ˢ (univ : Set ℝ)) ⊆
        interior (actualTrimmedPieceDomain Gamma F z b)
    else e.symm '' (Ioo R (R + 1) ×ˢ (univ : Set ℝ)) ⊆
        interior (actualTrimmedPieceDomain Gamma F z b) := by
  dsimp only
  let R := physicalTrimmingRadius (finiteCutBoundaryPeriod Gamma F hs hd z hz k) b
  have hR : 0 < R := physicalTrimmingRadius_pos _ b
    (finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k)
    (hb _ (boundaryComponentLift Gamma F hs hd z hz k).val.1.property)
  have hsub := interior_mono (actualTrimmedPieceDomain_subset Gamma F z b)
  rcases actual_native_boundary_trimmed_outer_unit Gamma F hs hd z hz k b hb hsmall with hp | hn
  · have he := actual_native_inward_radius_eq_catalog Gamma F hs hd z hz k R (R + 1) R R
      hR (Or.inl ⟨rfl, rfl, rfl⟩) (hp.trans hsub)
    split_ifs with h
    · simp only [ite_eq_left h] at he
      exact (ne_of_gt hR (by linarith)).elim
    · exact hp
  · have he := actual_native_inward_radius_eq_catalog Gamma F hs hd z hz k
      (-(R + 1)) (-R) R (-R) hR (Or.inr ⟨rfl, rfl, rfl⟩) (hn.trans hsub)
    split_ifs with h
    · exact hn
    · simp only [ite_eq_right h] at he
      exact (ne_of_gt hR (by linarith)).elim

omit z hz in
/-- The two original global catalog incidences have opposite actual inward radii. -/
theorem actual_global_catalog_radii_opposite (b : ℝ) (c : F) :
    let e := globalSideEquiv Gamma F hs hd
    let a := e.symm (c, true)
    let d := e.symm (c, false)
    actualNativeCatalogRadius Gamma F hs hd (GlobalFactory.lift Gamma F a.1)
        (GlobalFactory.lift_mem Gamma F a.1) b a.2 =
      -physicalTrimmingRadius (Classes.length Gamma c.val) b ∧
    actualNativeCatalogRadius Gamma F hs hd (GlobalFactory.lift Gamma F d.1)
        (GlobalFactory.lift_mem Gamma F d.1) b d.2 =
      physicalTrimmingRadius (Classes.length Gamma c.val) b := by
  dsimp only
  have hsig (s : Bool) :
      finiteCutSideEmbedding Gamma F hs hd
        (GlobalFactory.lift Gamma F ((globalSideEquiv Gamma F hs hd).symm (c, s)).1)
        (GlobalFactory.lift_mem Gamma F ((globalSideEquiv Gamma F hs hd).symm (c, s)).1)
        ((globalSideEquiv Gamma F hs hd).symm (c, s)).2 = (c, s) := by
    exact (globalSideEquiv Gamma F hs hd).apply_symm_apply (c, s)
  have hperiod (s : Bool) : finiteCutBoundaryPeriod Gamma F hs hd
      (GlobalFactory.lift Gamma F ((globalSideEquiv Gamma F hs hd).symm (c, s)).1)
      (GlobalFactory.lift_mem Gamma F ((globalSideEquiv Gamma F hs hd).symm (c, s)).1)
      ((globalSideEquiv Gamma F hs hd).symm (c, s)).2 = Classes.length Gamma c.val := by
    exact congrArg (fun p : F × Bool => Classes.length Gamma p.1.val) (hsig s)
  constructor
  · simp only [actualNativeCatalogRadius, hsig true, hperiod true]
    simp
  · simp only [actualNativeCatalogRadius, hsig false, hperiod false]
    simp

end WP.V5.Stage1.FermiCollar
