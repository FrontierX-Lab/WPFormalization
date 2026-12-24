import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNTwistWordDerivative
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingletonTreeRetwist

/-! Transport from the actual singleton cut chambers gives the
relative deformation of the endpoint rows of each marked ideal arc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.RootedHolonomy.PositiveFrame (project)

variable {R : CofiniteSurfaceGroup} (a : PSLAxis R.val) (D : CutSides a)

local notation "A" => (fun _ : Fin 1 => a)
local notation "T" => dualGraph R.val A
local notation "u" => (actualSingleCutComponentEquiv R.val a D.left)

/-- For every actual chamber its path frame intertwines the old and new
marked deck actions, along the literal singleton-cut tree. -/
theorem actual_origin_singleton_twist_chamber_transport
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (rho sigma : Representation R) (Q : SL(2, ℝ)) (t : ℝ)
    (hSep : SeparatingPresentation.{0} D) (hTw : SeparatingTwistRelation D rho sigma Q t) :
    ∃ hT : (T).IsTree,
      let w := original_singleton_physical_weight a D rho Q t
      let q := treePathProduct hT w u
      (∀ x y : Vertex R.val A, ∀ p : (T).Walk x y,
        q y = q x * treeWalkProduct w p) ∧
      (∀ d : Deck R.val, ∀ x : Vertex R.val A,
        sigma.hom d * q x = q (d • x) * rho.hom d) := by
  obtain ⟨hT,hDeck⟩ := original_singleton_tree_reads_raw_physical_twist a D hSimple
    rho sigma Q t (Or.inl ⟨hSep,hTw⟩)
  obtain ⟨_,_,hAct,_,_,_,_⟩ := actual_single_cuff_tree_readout R.val a D hSimple
  obtain ⟨_,hRev,hCov,_⟩ := original_singleton_physical_weight_properties a D hSimple rho Q hTw.1 t
  let w := original_singleton_physical_weight a D rho Q t
  have hInv (x y : Vertex R.val A) (_ : (T).Adj x y) : w y x = (w x y)⁻¹ := hRev x y
  have hCov' (d : Deck R.val) (x y : Vertex R.val A) (_ : (T).Adj x y) :
      w (d • x) (d • y) = rho.hom d * w x y * (rho.hom d)⁻¹ := hCov d x y
  refine ⟨hT,?_,?_⟩
  · intro x y p
    rw [←treePathProduct_eq_walk hT w hInv p,treePathProduct_trans hT w hInv u x y]
  · intro d x
    have h := treeRetwistDeck_vertex_transport hT hAct rho.hom w hInv hCov' u x d
    rwa [treeRetwistDeck_apply,←hDeck d] at h

/-- A chosen old cusp row of fixed width stays a cusp row of the same width
after the actual transport of the chamber fixed by its marked peripheral. -/
theorem actual_origin_singleton_twist_preserves_peripheral_normalization
    (rho sigma : Representation R) (d : Deck R.val) (q M : SL(2, ℝ)) (k : PSL2)
    (hOld : (project M) * rho.hom d * (project M)⁻¹ = k)
    (hMove : sigma.hom d * project q = project q * rho.hom d) :
    project (M*q⁻¹) * sigma.hom d * (project (M*q⁻¹))⁻¹ = k := by
  rw [map_mul,map_inv,←hOld,mul_inv_rev,inv_inv]
  calc
    _ = project M * (project q)⁻¹ * (sigma.hom d * project q) * (project M)⁻¹ := by group
    _ = _ := by rw [hMove]; group

/-- The common actual chamber frame cancels from the physical edge readout.
The remaining deformation uses precisely the relative path between its ends. -/
theorem actual_origin_physical_lambda_chamber_path (M N Q W : SL(2, ℝ)) :
    actualOriginPhysicalLambda (M*Q⁻¹) (N*(Q*W)⁻¹) =
      actualOriginPhysicalLambda M (N*W⁻¹) := by
  rw [mul_inv_rev,←mul_assoc,actual_origin_physical_lambda_right_frame]

end WP.V5.Brownian.BC
