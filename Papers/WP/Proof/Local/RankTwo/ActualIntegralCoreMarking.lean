import Papers.WP.Proof.Local.RankTwo.ActualCoreTopology
import Papers.WP.Proof.Local.RankTwo.IntegralCoreMarking
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! The actual two-generator convex core has its own integral homology marking. -/

noncomputable section

open Set CategoryTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.RankTwo

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1 WP.Topology
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut
open WP.External.HyperbolicPacking

/-- The two original generating loops give an integral basis of the
original group abelianization. The rank lower bound comes from the
Euler identity of the genuine connected finite-cut core. -/
theorem actual_two_generator_integral_h1_marking (Γ : SurfaceGroup)
    (l : SL2Lift (Deck Γ)) (a b : Deck Γ)
    (hgen : Subgroup.closure ({a,b} : Set (Deck Γ)) = ⊤) (hn : ¬Commute a b) :
    ∃ e : H1Marking (Deck Γ), (e (Abelianization.of a)).toAdd = (1,0) ∧
      (e (Abelianization.of b)).toAdd = (0,1) := by
  let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
  have hfg : (Deck Γ).FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_iff.mpr ⟨{a,b},hgen,(Set.finite_singleton b).insert a⟩)
  have hnc : ¬IsCyclic (Deck Γ) := fun h => by
    let : IsCyclic (Deck Γ) := h
    exact hn (mul_comm' a b)
  let C := CoreCover.coreDomain (Deck Γ)
  let hInv := FGCore.core_invariant (Deck Γ) l
  let hClosed := CoreCover.coreDomain_closed (Deck Γ)
  let hConv := CoreCover.coreDomain_convex (Deck Γ)
  let hG := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  let o := hG.1.choose
  let ho := hG.1.choose_spec
  let hB := CompactCoreBoundary.core_boundary_compact (Deck Γ) l hfg hnc
  let E := wallEvenSL l.group C o ho
  let : DiscreteTopology E := wallEvenSL_discrete l.group C hInv hClosed hConv hG.2.1 o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free l.group C hInv hClosed hConv hG.2.1 o ho
  let F := CoreDoubleSeam.seamClasses l.group C hInv hClosed hConv hG.2.1 o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen l.group C hInv hClosed hConv hG.2.1 o ho hB ho
  let hD := CoreCatalogue.even_finite_area l.group C hInv hClosed hConv hG.2.1 o ho hG.2.2.1
  let hs := CoreDoubleSeam.seamClasses_simple l.group C hInv hClosed hConv hG.2.1 o ho hB
  let hd := CoreDoubleSeam.seamClasses_disjoint l.group C hInv hClosed hConv hG.2.1 o ho hB
  let B := FiniteCut.OriginalBD.borderedGeometry E F o hO hD hs hd
  let X := B.surface.Point
  let : PathConnectedSpace X := SupportEuler.native_pathConnectedSpace E F o hO hD hs hd
  have hN : B.negativeEuler = 1 :=
    (two_generated_actual_core_topological_type Γ l a b hgen hn).2.1
  obtain ⟨x,⟨e⟩⟩ : ∃ x : X, Nonempty (FundamentalGroup X x ≃* l.groupᵐᵒᵖ) := by
    change ∃ x : (CoreDoubleSeam.coreBorderedGeometry (Deck Γ) l hfg hnc).surface.Point,
      Nonempty (FundamentalGroup _ x ≃* l.groupᵐᵒᵖ)
    rw [CoreDoubleSeam.coreBorderedGeometry_surface]
    exact ⟨restrictedProjection l.group C ⟨o,interior_subset ho⟩,
      ⟨CorePI1.fundamentalGroupEquiv l.group C hInv hConv ⟨o,interior_subset ho⟩⟩⟩
  let eG := (l.equivalence.symm.trans (MulEquiv.inv' l.group)).trans e.symm
  obtain ⟨p,hp⟩ := CoreGenerator.rational_degree_one_loop_span X x
  let f := p.comp eG.toMonoidHom
  have hSpan : Submodule.span ℚ (range fun g => (f g).toAdd) = ⊤ := by
    change Submodule.span ℚ (range ((fun u => (p u).toAdd) ∘ eG)) = ⊤
    rw [Function.Surjective.range_comp eG.surjective]
    exact hp
  let h₀Iso : RationalHomology.group X 0 ≅ ModuleCat.of ℚ ℚ :=
    asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℚ ℚ))
  have h₀ : Module.finrank ℚ (RationalHomology.group X 0) = 1 := by
    rw [h₀Iso.toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  have hEuler := OriginalBD.oldChi_eq_rawBetti E F o hO hD hs hd
  rw [CWCount.oldChi_eq_negativeEuler E F o hO hD hs hd] at hEuler
  change -(B.negativeEuler : ℤ) =
    (Module.finrank ℚ (RationalHomology.group X 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group X 1) +
      Module.finrank ℚ (RationalHomology.group X 2) at hEuler
  rw [hN,h₀] at hEuler
  have hDim : 2 ≤ Module.finrank ℚ (RationalHomology.group X 1) := by omega
  exact h1Marking_of_two_generator_rational_image a b hgen f hSpan hDim

end WP.V5.Local.RankTwo
