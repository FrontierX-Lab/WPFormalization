import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualLiftedLineExterior
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Periods
import Papers.WP.Proof.Geometry.PowerAxisRange
import Papers.WP.Proof.Geometry.ActualIdealCycleParabolic

/-! Every original physical boundary line met by the cyclic exterior
must be its cuff's unique hyperbolic axis. In the remaining case the
actual exterior is wholly inside the original convex domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.FreeLoops PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CompactCoreBoundary

/-- Any complete original physical wall contacting an actual lifted
periodic exterior is precisely the axis of that exterior's original
monodromy. The compact physical frontier gives the wall period. -/
theorem actual_periodic_exterior_physical_axis
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C)
    (hGeo : LocallyGeodesicBoundary C) (hPhysical : IsCompact (frontier (imageDomain Γ C)))
    (K : Set (OrbitSurface Γ)) (hInside : OrbitSurface.projection Γ ⁻¹' K ⊆ interior C)
    (z : ℍ) (hz : z ∈ (OrbitSurface.projection Γ ⁻¹' K)ᶜ) (γ : Γ)
    (hStab : MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ z) =
      Subgroup.zpowers γ) (p : ℍ) (hp : p ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ z)
    (hFront : p ∈ frontier C) :
    ∃ hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|,
      p ∈ range (hyperbolicAxis γ hγ) ∧ range (hyperbolicAxis γ hγ) ⊆
        connectedComponentIn (OrbitSurface.projection Γ ⁻¹' K)ᶜ z ∩ frontier C := by
  let W := OrbitSurface.projection Γ ⁻¹' K
  let V := connectedComponentIn Wᶜ z
  let : CompactSpace (frontier (imageDomain Γ C)) := isCompact_iff_compactSpace.mp hPhysical
  let : CompactSpace (boundary Γ C) := (boundaryAmbientHomeomorph Γ C hInv hClosed).symm.compactSpace
  have hB : IsCompact (boundary Γ C) := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨P,hpP,hP⟩ := normalized_complete_boundary C hGeo p hFront
  obtain ⟨u,hu⟩ := exists_boundary_primitiveAxis_of_boundaryCompact Γ C hInv hClosed hGeo hB P hP
  have hUFront : range u.axis ⊆ frontier C := hu.symm ▸ hP
  have hpU : p ∈ range u.axis := hu.symm ▸ hpP
  have hUR : range u.axis ⊆ Wᶜ := fun _ hu hW => (hUFront hu).2 (hInside hW)
  have hUV : range u.axis ⊆ V := by
    have hComp : connectedComponentIn Wᶜ p = V := (connectedComponentIn_eq hp).symm
    rw [←hComp]
    exact (isPreconnected_range u.isometry.continuous).subset_connectedComponentIn hpU hUR
  let δ := (deckEquiv Γ).symm u.deck
  have hd : u.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hδHyp := representedAxis_hyperbolic Γ u δ hd
  have hδAxis := representedAxis_range_eq Γ u δ hδHyp hd
  have hTrans (t : ℝ) : (δ : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    have h := u.translates t
    rwa [hd,deckEquiv_apply] at h
  let D : ℍ ≃ₜ ℍ := Homeomorph.smul (δ : SL(2, ℝ))
  have hD : D '' W = W := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      change OrbitSurface.projection Γ (δ • b) ∈ K
      rwa [OrbitSurface.projection_smul]
    · intro ha
      refine ⟨δ⁻¹ • a,?_,smul_inv_smul δ a⟩
      change OrbitSurface.projection Γ (δ⁻¹ • a) ∈ K
      rwa [OrbitSurface.projection_smul]
  have hδV : δ ∈ MulAction.stabilizer Γ V := by
    have hBase : u.axis 0 ∈ V := hUV (mem_range_self 0)
    have hBaseW : u.axis 0 ∈ Wᶜ := connectedComponentIn_subset _ _ hBase
    have hNext : D (u.axis 0) ∈ V := by
      change (δ : SL(2, ℝ)) • u.axis 0 ∈ V
      rw [hTrans]
      exact hUV (mem_range_self _)
    change D '' V = V
    calc
      _ = D '' connectedComponentIn Wᶜ (u.axis 0) := congrArg (fun S => D '' S)
        (connectedComponentIn_eq hBase)
      _ = connectedComponentIn Wᶜ (D (u.axis 0)) := by
        rw [D.image_connectedComponentIn hBaseW,D.image_compl,hD]
      _ = V := (connectedComponentIn_eq hNext).symm
  have hδPow : δ ∈ Subgroup.zpowers γ := hStab ▸ hδV
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hδPow
  have hPow : (δ : SL(2, ℝ)) = (γ : SL(2, ℝ)) ^ n := (congrArg Subtype.val hn).symm
  have hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
    by_contra! hnot
    have hEq := hnot.antisymm (abs_trace_ge_two Γ γ)
    obtain ⟨Q,q,hform⟩ := exists_signed_unipotent_frame γ hEq
    by_cases hq : q = 0
    · have hf : ∀ x : ℍ, inFrame Q γ • x = x := by
        intro x
        rw [signed_unipotent_action _ _ hform,hq,zero_vadd]
      have hc : Q * inFrame Q γ = (γ : SL(2, ℝ)) * Q := by
        simp only [inFrame]
        group
      have hFix : γ • (Q • (UpperHalfPlane.I : ℍ)) = Q • (UpperHalfPlane.I : ℍ) := by
        change (γ : SL(2, ℝ)) • (Q • (UpperHalfPlane.I : ℍ)) = Q • (UpperHalfPlane.I : ℍ)
        rw [←mul_smul,←hc,mul_smul,hf]
      have hOne := IsCancelSMul.eq_one_of_smul hFix
      rw [hOne,Subgroup.coe_one,one_zpow] at hPow
      norm_num [hPow, Matrix.trace_fin_two] at hδHyp
    · have hTrace := abs_trace_zpow_of_signed_frame Q γ q hq hform n
      rw [← hPow] at hTrace
      exact hδHyp.ne' hTrace
  have hSame : range u.axis = range (hyperbolicAxis γ hγ) := hδAxis.trans
    (WP.Geometry.HyperbolicCollar.range_hyperbolicAxis_eq_of_zpow δ γ hδHyp hγ n hPow)
  refine ⟨hγ,hSame ▸ hpU,?_⟩
  rw [←hSame]
  exact subset_inter hUV hUFront

/-- An ambient exterior touching the original interior and disjoint from
its physical frontier is wholly within that actual interior. -/
theorem actual_periodic_exterior_inside_of_no_physical
    (C V : Set ℍ) (hC : IsClosed C) (hV : IsPreconnected V)
    (hAnchor : (closure V ∩ interior C).Nonempty) (hFree : Disjoint V (frontier C)) :
    V ⊆ interior C := by
  have hSides : V ⊆ interior C ∪ Cᶜ := by
    intro p hp
    by_cases h : p ∈ interior C
    · exact Or.inl h
    · exact Or.inr (fun hpC => disjoint_left.mp hFree hp ⟨subset_closure hpC,h⟩)
  apply (hV.subset_or_subset isOpen_interior hC.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hSides).resolve_right
  intro hOutside
  obtain ⟨p,hp,hpI⟩ := hAnchor
  obtain ⟨q,hq,hqV⟩ := mem_closure_iff.mp hp _ isOpen_interior hpI
  exact hOutside hqV (interior_subset hq)

end WP.V5.Stage1.SupportRelativeCandidate
