import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCoreThreeEndedQuotient
import Papers.WP.Proof.Geometry.ActualPrescribedPantsCore
import Papers.WP.Proof.Geometry.ActualReflectionPhysicalEndCatalogue
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Actual

/-! Every prescribed original reflection trinion has the topology of
the complete three-puncture reference, with the same actual peripheral words. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Local.RankTwo WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.FunnelPingPongProof (free_bool_generators_not_commute)

private theorem original_free_bool_marks_generate {G : Type*} [Group G]
    (e : FreeGroup Bool ≃* G) :
    Subgroup.closure ({e (FreeGroup.of true),e (FreeGroup.of false)} : Set G) = ⊤ := by
  have h : e.toMonoidHom '' range (FreeGroup.of : Bool → FreeGroup Bool) =
      {e (FreeGroup.of true),e (FreeGroup.of false)} := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      cases i <;> simp
    · intro hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨_,⟨true,rfl⟩,rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        subst x
        exact ⟨_,⟨false,rfl⟩,rfl⟩
  rw [←h,←MonoidHom.map_closure,FreeGroup.closure_range_of,Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr e.surjective

/-- The original effective deck as its actual discrete torsion-free surface group. -/
def effectiveReflectionPantsSurface (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ]
    [IsCancelSMul Δ ℍ] (f : FreeGroup Bool ≃* Δ) : SurfaceGroup := by
  let G := effectiveReflectionDeck Δ
  let : DiscreteTopology G := effectiveReflectionDeck_discrete Δ
  let e := f.trans (effectiveReflectionDeck_lift Δ).equivalence
  have hTF : TorsionFree G := by
    intro a k hk h
    have hPow : e.symm a ^ k = 1 := by rw [←map_pow,h,map_one]
    have he : e.symm a = 1 := (pow_eq_one_iff_left (Nat.ne_of_gt hk)).mp hPow
    exact e.symm.injective (he.trans (map_one _).symm)
  exact ⟨⟨{toSubgroup := G,isClosed' := Subgroup.isClosed_of_discreteTopology}⟩,
    (show DiscreteTopology G from inferInstance),hTF⟩

/-- The same freely marked actual reflection deck, with three genuine
ends of its core, has the complete actual pants topology. -/
theorem effectiveReflectionDeck_complete_pants_topology
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (f : FreeGroup Bool ≃* Δ)
    (hCount : Nat.card (ParabolicCuspClass Δ) +
      Nat.card (ConnectedComponents
      (boundary Δ (CoreCover.coreDomain (effectiveReflectionDeck Δ)))) = 3) :
    Nonempty (OrbitSurface Δ ≃ₜ PantsInterior) := by
  let G := effectiveReflectionDeck Δ
  let : DiscreteTopology G := effectiveReflectionDeck_discrete Δ
  let : IsCancelSMul G ℍ := effectiveReflectionDeck_free Δ
  let l := effectiveReflectionDeck_lift Δ
  let e := f.trans l.equivalence
  let T := effectiveReflectionPantsSurface Δ f
  let a := e (FreeGroup.of true)
  let b := e (FreeGroup.of false)
  have hGen : Subgroup.closure ({a,b} : Set G) = ⊤ := original_free_bool_marks_generate e
  have hNon : ¬ Commute a b := by
    intro h
    apply free_bool_generators_not_commute
    apply e.injective
    simpa only [map_mul] using h.eq
  have hFG : G.FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_iff.mpr ⟨{a,b},hGen,(Set.finite_singleton b).insert a⟩)
  have hNC : ¬ IsCyclic G := by
    intro h
    let : IsCyclic G := h
    exact hNon (mul_comm' _ _)
  let B := CoreDoubleSeam.coreBorderedGeometry G l hFG hNC
  have hRes := two_generated_actual_core_topological_type T l a b hGen hNon
  have hT : B.genus = 0 ∧ B.cusps + B.boundaries = 3 := by
    have hAlt : (B.genus = 0 ∧ B.cusps + B.boundaries = 3) ∨
        (B.genus = 1 ∧ B.cusps + B.boundaries = 1) := hRes.2.2.2.2
    have hCu : B.cusps = Nat.card (ParabolicCuspClass Δ) := hRes.2.2.1
    have hBd : B.boundaries =
        Nat.card (ConnectedComponents (boundary Δ (CoreCover.coreDomain G))) := hRes.2.2.2.1
    rcases hAlt with h | h
    · exact h
    · have hm := h.2
      rw [hCu,hBd] at hm
      change Nat.card (ParabolicCuspClass Δ) +
        Nat.card (ConnectedComponents (boundary Δ (CoreCover.coreDomain G))) = 3 at hCount
      rw [hCount] at hm
      omega
  let hK := StrongFGCore.Classical.finitelyGenerated_core_geometry G l hFG hNC
  let C := CoreCover.coreDomain G
  exact actual_three_ended_convex_core_complete_quotient Δ C (FGCore.core_invariant G l)
    (CoreCover.coreDomain_closed G) (CoreCover.coreDomain_convex G) hK.2.1
    hK.1.choose hK.1.choose_spec (CompactCoreBoundary.core_boundary_compact G l hFG hNC)
    hK.2.2.1 hT

/-- An arbitrary prescribed nonnegative triple with one positive waist
has its exact physical pants model and complete source topology. -/
theorem exists_prescribed_pants_with_complete_topology
    (ell₀ ell₁ ell₂ : ℝ) (h₀ : 0 < ell₀) (h₁ : 0 ≤ ell₁) (h₂ : 0 ≤ ell₂) :
    let L : Fin 3 → ℝ := ![ell₀, ell₁, ell₂]
    ∃ (Δ : Subgroup SL(2, ℝ)) (f : FreeGroup Bool ≃* Δ),
      ∃ _ : DiscreteTopology Δ, ∃ _ : IsCancelSMul Δ ℍ,
      Nonempty (OrbitSurface Δ ≃ₜ PantsInterior) ∧
      (∀ i : Fin 3, let d := f (prescribedPantsEndWords i)
        |Matrix.trace d.val.val| = 2 * Real.cosh (L i / 2) ∧
        (0 < L i → WP.Geometry.HyperbolicModel.Axial.translationLength d.val = L i) ∧
        (L i = 0 → d.val.val.IsParabolic) ∧
        (∀ (a : Δ) (m : ℕ), 2 ≤ m → a^m ≠ d) ∧
        ∀ K : Set (OrbitSurface Δ), IsCompact K →
          ∃ (x : ℍ) (p : Path x (d • x)), ∀ t, OrbitSurface.projection Δ (p t) ∉ K) := by
  obtain ⟨Δ,f,hD,hF,hLabels,B,hDom,hDeck,hEuler,hArea,hCusp,hBound,hGenus,hEnds⟩ :=
    exists_prescribed_pants_marked_core ell₀ ell₁ ell₂ h₀ h₁ h₂
  let : DiscreteTopology Δ := hD
  let : IsCancelSMul Δ ℍ := hF
  have hCount : Nat.card (ParabolicCuspClass Δ) +
      Nat.card (ConnectedComponents
        (boundary Δ (CoreCover.coreDomain (effectiveReflectionDeck Δ)))) = 3 := by
    rwa [←hCusp,←hBound]
  refine ⟨Δ,f,hD,hF,effectiveReflectionDeck_complete_pants_topology Δ f hCount,?_⟩
  intro i
  exact hLabels i

end WP.V5.Local.BorderedSource
