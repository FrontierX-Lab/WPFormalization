import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbitEdgeWeights
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TreeRetwistDeckTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeSeparatingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeNonseparatingTwist
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer

/-! The original normalized physical twist is the genuine singleton cut
tree transport, with its chosen left original chamber as root. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_add)
open WP.V5.RootedHolonomy.PositiveFrame (project)

private theorem physicalSlides_commute (Q : SL(2,ℝ)) (s t : ℝ) :
    Commute (physicalAxisTranslation Q s) (physicalAxisTranslation Q t) := by
  change project (Q*diagonal s*Q⁻¹)*project (Q*diagonal t*Q⁻¹) =
    project (Q*diagonal t*Q⁻¹)*project (Q*diagonal s*Q⁻¹)
  rw [←map_mul,←map_mul]
  apply congrArg project
  calc
    _ = Q*(diagonal s * diagonal t)*Q⁻¹ := by group
    _ = Q*(diagonal t * diagonal s)*Q⁻¹ := by rw [←diagonal_add,←diagonal_add,add_comm s t]
    _ = _ := by group

variable {R : CofiniteSurfaceGroup} (a : PSLAxis R.val) (D : CutSides a)

local notation "A" => (fun _ : Fin 1 => a)
local notation "T" => dualGraph R.val A
local notation "H" => actualSingleCutComponentEquiv R.val a
local notation "u" => H D.left
local notation "v" => H D.right

/-- The graph weights are the literal physical translations on the
chosen directed lift and its actual deck translates. -/
def original_singleton_physical_weight (rho : Representation R) (Q : SL(2,ℝ)) (t : ℝ) :
    Vertex R.val A → Vertex R.val A → PSL2 :=
  orbitPhysicalWeight rho.hom u v (physicalAxisTranslation Q t)

/-- The actual singleton wall weights are equivariant, have inverse
opposite orientation, and vanish at a contracted edge. -/
theorem original_singleton_physical_weight_properties
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (rho : Representation R) (Q : SL(2,ℝ)) (hNorm : NormalizesImageAxis rho a.deck Q) (t : ℝ) :
    let w := original_singleton_physical_weight a D rho Q t
    (∀ x, w x x = 1) ∧ (∀ x y, w y x = (w x y)⁻¹) ∧
    (∀ d : Deck R.val, ∀ x y, w (d • x) (d • y) = rho.hom d*w x y*(rho.hom d)⁻¹) ∧
    w u v = physicalAxisTranslation Q t := by
  classical
  obtain ⟨_,hUV,_,_,_,hNoFlip,hEdge⟩ := actual_single_cuff_tree_readout R.val a D hSimple
  let k := physicalAxisTranslation Q t
  have hFix (d : Deck R.val) (hdU : d • u = u) (hdV : d • v = v) : Commute (rho.hom d) k := by
    have hd : d ∈ edgeStabilizer R.val A u v := ⟨hdU,hdV⟩
    rw [hEdge,D.edgeCyclic] at hd
    obtain ⟨z,hz⟩ := hd
    rw [←hz,map_zpow,hNorm.2]
    exact (physicalSlides_commute Q (physicalLength (rho.hom a.deck)) t).zpow_left z
  refine ⟨fun x => ?_,orbitPhysicalWeight_reverse rho.hom u v k hNoFlip,
    orbitPhysicalWeight_equivariant rho.hom u v k hFix hNoFlip,?_⟩
  · have h : ¬ orbitDirectedEdge (Γ := Deck R.val) u v x x := by
      rintro ⟨d,hdU,hdV⟩
      apply hUV.ne
      have he := congrArg (fun z : Vertex R.val A => d⁻¹ • z) (hdU.trans hdV.symm)
      simpa only [inv_smul_smul] using he
    unfold original_singleton_physical_weight orbitPhysicalWeight
    simp only [dite_eq_right h]
  · have h := orbitPhysicalWeight_forward rho.hom u v k hFix 1
    change orbitPhysicalWeight rho.hom u v k u v = k
    simpa only [one_smul,map_one,one_mul,inv_one,mul_one] using h

/-- The original physical correspondence on raw marked homomorphisms
is the actual singleton edge transport with its original based words. -/
theorem original_singleton_tree_reads_raw_physical_twist
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (rho sigma : Representation R) (Q : SL(2,ℝ)) (t : ℝ)
    (hTw : (SeparatingPresentation.{0} D ∧ SeparatingTwistRelation D rho sigma Q t) ∨
      (∃ S : NonseparatingSides D, NonseparatingPresentation.{0} S ∧ NonseparatingTwistRelation S rho sigma Q t)) :
    ∃ hT : (T).IsTree, ∀ d : Deck R.val,
      sigma.hom d = treePathProduct hT (original_singleton_physical_weight a D rho Q t) u (d • u) * rho.hom d := by
  obtain ⟨hT,hUV,hAct,_,_,_,_⟩ := actual_single_cuff_tree_readout R.val a D hSimple
  have hNorm : NormalizesImageAxis rho a.deck Q := by
    rcases hTw with h | ⟨_,_,h⟩
    · exact h.2.1
    · exact h.1
  let k := physicalAxisTranslation Q t
  let w := original_singleton_physical_weight a D rho Q t
  obtain ⟨_,hRev,hCov,hValue⟩ := original_singleton_physical_weight_properties a D hSimple rho Q hNorm t
  change w u v = k at hValue
  have hWInv (x y : Vertex R.val A) (_ : (T).Adj x y) : w y x = (w x y)⁻¹ := hRev x y
  have hWCov (d : Deck R.val) (x y : Vertex R.val A) (_ : (T).Adj x y) :
      w (d • x) (d • y) = rho.hom d*w x y*(rho.hom d)⁻¹ := hCov d x y
  let s := treeRetwistDeck hT hAct rho.hom w hWInv hWCov u
  have hL (x : FN.componentStabilizer a D.left) : s x.val = rho.hom x.val := by
    have hx := Eq.mpr (congrArg (fun K : Subgroup (Deck R.val) => x.val ∈ K)
      (actualSingleCutComponentEquiv_stabilizer R.val a D.left)) x.property
    change x.val • u = u at hx
    rw [show s x.val = treePathProduct hT w u (x.val • u)*rho.hom x.val from rfl,
      hx,treePathProduct_self hT w hWInv,one_mul]
  have hR (x : FN.componentStabilizer a D.right) : s x.val = k*rho.hom x.val*k⁻¹ := by
    have hx := Eq.mpr (congrArg (fun K : Subgroup (Deck R.val) => x.val ∈ K)
      (actualSingleCutComponentEquiv_stabilizer R.val a D.right)) x.property
    change x.val • v = v at hx
    have h := treeRetwistDeck_fixed_vertex hT hAct rho.hom w hWInv hWCov u v x.val hx
    rw [treePathProduct_adj hT w hWInv hUV,hValue] at h
    exact h
  have hEq : sigma.hom = s := by
    rcases hTw with ⟨hSep,h⟩ | ⟨S,hNS,h⟩
    · exact separating_hom_eq_of_same_side_values D hSep sigma.hom s
        (fun x => (h.2.1 x).trans (hL x).symm) (fun x => (h.2.2 x).trans (hR x).symm)
    · have hShift : S.stableLetter • u = v := by
        change componentAction R.val A S.stableLetter u = v
        apply componentRegion_injective R.val A
        rw [componentRegion_move,actualSingleCutComponentEquiv_region,actualSingleCutComponentEquiv_region]
        exact S.sideImage
      have hS : s S.stableLetter = k*rho.hom S.stableLetter := by
        change treePathProduct hT w u (S.stableLetter • u)*rho.hom S.stableLetter = _
        rw [hShift,treePathProduct_adj hT w hWInv hUV,hValue]
      exact nonseparating_hom_eq_of_same_component_values S hNS sigma.hom s
        (h.2.2.trans hS.symm) (fun x => (h.2.1 x).trans (hL x).symm)
  exact ⟨hT,fun d => congrArg (fun f : Deck R.val →* PSL2 => f d) hEq⟩

#print axioms original_singleton_physical_weight_properties
#print axioms original_singleton_tree_reads_raw_physical_twist

end WP.V5.BoundaryRelabelProposal
