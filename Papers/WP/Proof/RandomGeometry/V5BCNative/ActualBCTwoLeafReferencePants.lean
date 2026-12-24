import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafSimpleGeodesic
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootCuspCount
import Papers.WP.Proof.Local.GenuineCutModuli.FullRankNativeCutTrivalence
import Papers.WP.Proof.Local.GenuineCutModuli.ReferencePantsOfActualCut
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReferenceOneCuffSeparating

/-! The genuine four-cusp BC surface has a one-cuff reference chart
with its original two-child geodesic as that separating cuff. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.DisjointCarriers WP.V5.GenuineChildCut
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.CompleteFiniteType WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

/-- The literal finite quotient of the strict two-leaf cell is cofinite. -/
def actualBCTwoLeafCofinite (p : ℝ × ℝ) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    CofiniteSurfaceGroup := by
  refine ⟨actualGroup R.geometry.atlas R.geometry.holonomy,?_⟩
  unfold IsCofinite
  rw [actual_finite_developing_area R.geometry]
  change ENNReal.ofReal (2 * Real.pi * 2) ≠ 0 ∧ ENNReal.ofReal (2 * Real.pi * 2) ≠ ⊤
  exact ⟨(by positivity : 0 < ENNReal.ofReal (2 * Real.pi * 2)).ne',ENNReal.ofReal_ne_top⟩

set_option maxHeartbeats 600000 in
-- The native cut uses the literal original peripheral and axis bases.
set_option backward.isDefEq.respectTransparency false in
/-- The original BC cusp labels and the actual two-child axis form an
original separating reference pants decomposition of type (0,4). -/
theorem exists_actual_bc_two_leaf_reference_pants (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t := actualBCTwoLeafTree p
    let D := R.geometry.atlas
    let H := R.geometry.holonomy
    let vL : OpeningFoldIndex t := ⟨addressVertex (.inl t) [false] (by rfl),by rfl⟩
    let vR : OpeningFoldIndex t := ⟨addressVertex (.inl t) [true] (by rfl),by rfl⟩
    let g := actualFiniteLeafDeck D H vL * actualFiniteLeafDeck D H vR
    let T := actualBCTwoLeafCofinite p R
    let P : PeripheralSystem T.val 4 := R.cusps.peripheral
    let i : Fin (pantsDimension 0 4) := ⟨0, by decide⟩
    ∃ E : ReferencePants T P 0,
      (E.axis i).deck = g ∧ (E.axis i).period = physicalLength (g : PSL2) ∧
        Nonempty (SeparatingPresentation.{0} (E.sides i)) := by
  intro t D H vL vR g T P i
  obtain ⟨a,ha,hd,hPeriod⟩ := exists_actual_bc_two_leaf_simple_geodesic p hp R
  let A : Fin (pantsDimension 0 4) → PSLAxis T.val := fun _ => a
  have hA : IsSimpleCut T.val A := by
    refine ⟨fun _ => ha,?_⟩
    intro i j hij
    let _ : Subsingleton (Fin (pantsDimension 0 4)) := by
      change Subsingleton (Fin 1)
      infer_instance
    exact (hij (Subsingleton.elim i j)).elim
  let l := finiteAtlasLift D H
  let _ : DiscreteTopology l.group := lift_discrete (Deck T.val) l
  let _ : IsCancelSMul (Deck T.val) ℍ := native_free_of_torsionFree (Deck T.val) T.val.property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck T.val) l
  let hf := actual_finite_lifted_finite_area R.geometry
  have hGenus : geometricGenus l.group hf = 0 :=
    (actual_finite_BC_genus_and_cusp_number R.geometry).1
  let β := peripheralCuspClassEquiv T.val l P
  let κ := prescribedNativeTuple T.val l A
  obtain ⟨hK,hSimple,hDisjoint⟩ := prescribedNativeTuple_simple_disjoint T.val l A hA
  have hSt : Stable 0 4 := by decide
  have hPants := actual_full_rank_native_cut_trivalent l.group κ hK hSimple hDisjoint hf β
    hGenus hSt rfl
  obtain ⟨E,hE⟩ := exists_original_reference_pants_of_nonempty_trivalent_cut T l P hf A hA
    hSt i hPants
  refine ⟨E,?_,?_,⟨original_four_cusp_reference_separating_presentation E i⟩⟩
  · rw [hE]
    exact hd
  · rw [hE]
    exact hPeriod

end WP.V5.Brownian.BC.FiniteForestGeometry
