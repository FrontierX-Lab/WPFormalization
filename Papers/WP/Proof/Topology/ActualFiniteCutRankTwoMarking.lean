import Papers.WP.Proof.Critical.ActualSupportEuler.Native
import Papers.WP.Proof.Geometry.ActualCorePI1.Equivalence
import Papers.WP.Proof.Local.RankTwo.IntegralCoreMarking

/-! Two original generators of a finite-cut component of negative Euler one
give its own integral homology basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Topology
open WP.V5.Local.RankTwo WP.V5.Stage1

/-- The generator pair comes from the same based deck subgroup as the
finite-cut chamber, and the basis is of its original integral abelianization. -/
theorem actual_finite_cut_integral_h1_marking_of_two_generators
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hs : ∀ c ∈ F, InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint
      (Classes.trace Δ c) (Classes.trace Δ d))
    (hEuler : (OriginalBD.borderedGeometry Δ F z hz hf hs hd).negativeEuler = 1)
    (a b : pieceGroup Δ F z)
    (hgen : Subgroup.closure ({a,b} : Set (pieceGroup Δ F z)) = ⊤) :
    ∃ m : H1Marking (pieceGroup Δ F z),
      (m (Abelianization.of a)).toAdd = (1,0) ∧
      (m (Abelianization.of b)).toAdd = (0,1) := by
  let G := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let B := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  let X := B.surface.Point
  let : PathConnectedSpace X := SupportEuler.native_pathConnectedSpace Δ F z hz hf hs hd
  let w : C := ⟨z,interior_subset
    (component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz))⟩
  let x : X := restrictedProjection G C w
  let ψ : FundamentalGroup X x ≃* Gᵐᵒᵖ :=
    CorePI1.fundamentalGroupEquiv G C (pieceDomain_invariant Δ F z)
      (pieceDomain_geodesicallyConvex Δ F z) w
  let e := (MulEquiv.inv' G).trans ψ.symm
  obtain ⟨p,hp⟩ := CoreGenerator.rational_degree_one_loop_span X x
  let f := p.comp e.toMonoidHom
  have hSpan : Submodule.span ℚ (range fun h => (f h).toAdd) = ⊤ := by
    change Submodule.span ℚ (range ((fun u => (p u).toAdd) ∘ e)) = ⊤
    rw [Function.Surjective.range_comp e.surjective]
    exact hp
  let h₀Iso : RationalHomology.group X 0 ≅ ModuleCat.of ℚ ℚ :=
    asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℚ ℚ))
  have h₀ : Module.finrank ℚ (RationalHomology.group X 0) = 1 := by
    rw [h₀Iso.toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  have hE := OriginalBD.oldChi_eq_rawBetti Δ F z hz hf hs hd
  rw [CWCount.oldChi_eq_negativeEuler Δ F z hz hf hs hd] at hE
  change -(B.negativeEuler : ℤ) =
    (Module.finrank ℚ (RationalHomology.group X 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group X 1) +
      Module.finrank ℚ (RationalHomology.group X 2) at hE
  change B.negativeEuler = 1 at hEuler
  rw [hEuler,h₀] at hE
  have hDim : 2 ≤ Module.finrank ℚ (RationalHomology.group X 1) := by omega
  exact h1Marking_of_two_generator_rational_image a b hgen f hSpan hDim

end WP.Geometry.HyperbolicModel.FiniteCut
