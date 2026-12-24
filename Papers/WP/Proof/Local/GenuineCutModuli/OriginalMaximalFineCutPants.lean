import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildPantsDescriptors
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceTupleOrbitCompleteness
import Papers.WP.Proof.Local.GenuineCutModuli.CutFNDimensions

/-! A simple cut with the full number of stock child FN slots has genuine
pants pieces. Once the retained labels match, no extra genus comparison
is needed to identify its labelled descriptor. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

/-- A simple ordered family with the full physical coordinate rank is
maximal: every genuine native piece is three-ended of genus zero. -/
theorem original_native_maximal_fine_cut_is_pants
    (R : CofiniteSurfaceGroup) {g n : ℕ} (st : WP.Stable g n)
    (P : PeripheralSystem R.val n) (base : ReferencePants R P g)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin (pantsDimension g n) → PSLAxis R.val) (ha : IsSimpleCut R.val a) :
    let κ := prescribedNativeTuple R.val l a
    let hκ := prescribedNativeTuple_simple_disjoint R.val l a ha
    let hf := actual_reference_native_finite_area R l
    let β := peripheralCuspClassEquiv R.val l P
    let D := cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
    ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3 := by
  intro κ hκ hf β D c
  have hGenus := actual_reference_geometricGenus R l hf P base
  have hEuler := cut_euler l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
  change (∑ i : Fin D.components, D.genus i) + pantsDimension g n + 1 =
    CompleteFiniteType.geometricGenus l.group hf + D.components at hEuler
  rw [hGenus] at hEuler
  have hStable := native_marked_vertex_stable l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
  have hDim := pantsDimension_cut_add D st hStable hEuler
  have hSum : (∑ i : Fin D.components, pantsDimension (D.genus i) (D.boundaryCount i)) = 0 := by omega
  have hBound := Finset.single_le_sum
    (f := fun i : Fin D.components => pantsDimension (D.genus i) (D.boundaryCount i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ c)
  rw [hSum] at hBound
  have hC : WP.Stable (D.genus c) (D.boundaryCount c) := hStable c
  unfold pantsDimension at hBound
  unfold WP.Stable at hC
  omega

end WP.V5.GenuineChildCut
