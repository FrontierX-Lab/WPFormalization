import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceTrinion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGoldmanTwinWords

/-! Two adjacent chamber probes in the same gauge in every length fibre. -/


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.CuspLabels WP.V5.Local.CoreMarking WP.V5.Local.MarkedReference
open WP.V5.CutComponentFamily WP.V5.GenuineChildCut WP.V5.ReindexedCut
open WP.V5.Spectral.ActualCuspCountProof WP.V5.ActualCutFibre WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory MarkedCut
open WP.Geometry.HyperbolicCusps
open BorderedWP.TraceCoordinates (actual_original_pants_representations_conjugate)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g)

local notation "I" => Fin (pantsDimension g n)
local notation "Γ" => R.val
local notation "A" => E.axis
local notation "V" => Vertex Γ A

open WP.V5.Stage1.CoherentLift WP.V5.Local.WordMinimum GoldmanTwins
open Holonomy Holonomy.Goldman Holonomy.Goldman.Periods
local notation "T" => dualGraph Γ A
local notation "W" j:max => originalLiftedWall Γ A j 1


structure Panel (j : I) where
  left : V
  right : V
  distinct : left ≠ right
  near : (W j).val ⊆ frontier (CutTree.componentRegion Γ A left)
  far : (W j).val ⊆ frontier (CutTree.componentRegion Γ A right)
  fixedLeft : (A j).deck • left = left
  fixedRight : (A j).deck • right = right
  v : Deck Γ
  w : Deck Γ
  hv : v • left = left
  hw : w • right = right
  opposed : straddles E j v w

private theorem marker (j : I) (x : V)
    (hx : (W j).val ⊆ frontier (CutTree.componentRegion Γ A x)) :
    ∃ v : Deck Γ, v • x = x ∧ ¬ Commute (A j).deck v := by
  let l := classicalLift (Deck Γ) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) R.val.property.2
  obtain ⟨z,hz⟩ := CutTree.componentRegion_nonempty Γ A x
  obtain ⟨hz₀,hzF,hzS⟩ := inside E l x hz
  have hW : (W j).val = range (A j).axis := by
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range (A j).axis = _
    simp only [Subgroup.coe_one,one_smul,image_id']
  obtain ⟨u,hu,hne⟩ := choose_word E l j z hz₀
    (by rw [hzF]; exact (show (W j).val.Nonempty by rw [hW]; exact range_nonempty _).mono hx)
  exact ⟨_,hzS u hu,hne⟩

theorem panel_exists (j : I) : Nonempty (Panel E j) := by
  obtain ⟨x,y,hne,hx,hy,hL,hR,h₁,h₂⟩ :=
    actual_fine_retained_wall_has_based_shores Γ A j (E.sides j) ⟨E.simple,E.disjoint⟩
  obtain ⟨v,hv,hv'⟩ := marker E j x hx
  obtain ⟨w,hw,hw'⟩ := marker E j y hy
  refine ⟨x,y,hne,hx,hy,h₁,h₂,v,w,hv,hw,?_,?_,hv',hw'⟩
  · rw [← actualSingleCutComponentEquiv_stabilizer Γ (A j) (E.sides j).left,← hL]
    exact (original_singleton_cut_collapse_equivariant Γ A j v x).symm.trans
      (congrArg (original_singleton_cut_collapse Γ A j) hv)
  rw [← actualSingleCutComponentEquiv_stabilizer Γ (A j) (E.sides j).right,← hR]
  exact (original_singleton_cut_collapse_equivariant Γ A j w y).symm.trans
    (congrArg (original_singleton_cut_collapse Γ A j) hw)

namespace Panel
variable {E} {j : Fin (pantsDimension g n)} (p : Panel E j) {L : Fin n → ℝ}
  (F : BorderedWP.ClassicalFNCoordinates E L)

def first : Pair P L := auxiliaryPair F j p.v p.opposed.2.2.1
def second : Pair P L := auxiliaryPair F j p.w p.opposed.2.2.2

theorem around : Around E j (p.first F) (p.second F) := by
  refine ⟨opposite_pair F p.opposed,?_⟩
  intro k hk
  obtain ⟨γ,hγ⟩ := collapse E j p.distinct p.near p.far (v := p.v) (w := p.w) p.hv p.hw k hk
  refine ⟨γ,?_⟩
  rcases hγ with hl|hr
  · exact Or.inl (conjugate_triple _ hl)
  exact Or.inr (conjugate_triple _ hr)

theorem first_fixed : (p.first F).b • p.left = p.left := by
  change (p.v * (A j).deck * p.v⁻¹) • p.left = _
  rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr p.hv.symm,p.fixedLeft,p.hv]

theorem second_fixed : (p.second F).b • p.right = p.right := by
  change (p.w * (A j).deck * p.w⁻¹) • p.right = _
  rw [mul_smul,mul_smul,inv_smul_eq_iff.mpr p.hw.symm,p.fixedRight,p.hw]

end Panel

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
