import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShorePolygon
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPantsPeripheral

/-! One separating edge contributes once to each side and a returning edge twice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise
open WP.Geometry.HyperbolicModel.Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.BasedCarrier WP.Geometry.HyperbolicBoundary
namespace Shore
local notation "SL₂" => SL(2, ℝ)
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)



variable {n : ℕ} (D : MulticurveCutData n 1) (i j : Fin 1 × Fin 2) (hij : i ≠ j)
local notation "U" => D.edgeVertex i
local notation "V" => D.edgeVertex j
local notation "La" => {s // D.edgeVertex s = U}
local notation "Ca" => {s // D.cuspVertex s = U}
local notation "Cb" => {s // D.cuspVertex s = V}

include hij in
private theorem two_edges (x : Fin 1 × Fin 2) : x = i ∨ x = j := by
  fin_cases i <;> fin_cases j <;> fin_cases x <;> first | exact (hij rfl).elim | decide

include hij in
private theorem vertices (hc : D.ConnectedWithin Finset.univ) (c : Fin D.components) :
    c = U ∨ c = V := by
  have h := hc.2 (U) (Finset.mem_univ _) c (Finset.mem_univ _)
  induction h with
  | refl => exact Or.inl rfl
  | @tail x y _ hxy _ =>
    obtain ⟨_,_,e,h⟩ := hxy
    have he (p : Fin 1 × Fin 2) : D.edgeVertex p = U ∨ D.edgeVertex p = V :=
      (two_edges i j hij p).imp (congrArg _) (congrArg _)
    rcases h with hLeft | hRight
    · rw [← hLeft.2]
      exact he _
    · rw [← hRight.2]
      exact he _

theorem single_edge (hn : U ≠ V) :
    (Finset.univ : Finset (La)).toList = [⟨i,rfl⟩] := by
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simp)).mpr
  intro x
  simp only [Finset.mem_toList,Finset.mem_univ,List.mem_singleton,true_iff]
  apply Subtype.ext
  exact (two_edges i j (fun h => hn (congrArg _ h)) x.val).resolve_right
    (fun h => hn (x.property.symm.trans (congrArg _ h)))

include hij in
theorem returning_edges (he : U = V) :
    (Finset.univ : Finset (La)).toList.Perm [⟨j,he.symm⟩,⟨i,rfl⟩] := by
  have hn : (⟨j,he.symm⟩ : La) ≠ ⟨i,rfl⟩ := fun h => hij (congrArg Subtype.val h.symm)
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simp [hn])).mpr
  intro x
  simp only [Finset.mem_toList,Finset.mem_univ,List.mem_cons,List.not_mem_nil,or_false,true_iff]
  exact (two_edges i j hij x.val).symm.imp Subtype.ext Subtype.ext

include hij in
theorem returning_count (hc : D.ConnectedWithin Finset.univ) (he : U = V) :
    Fintype.card (Ca) = n := by
  have h (s : Fin n) : D.cuspVertex s = U := by
    rw [he]
    exact (vertices D i j hij hc _).elim (fun h => h.trans he) id
  rw [Fintype.card_subtype,Finset.filter_true_of_mem (fun s _ => h s),Finset.card_univ,
    Fintype.card_fin]

theorem separate_count (hc : D.ConnectedWithin Finset.univ) (hn : U ≠ V) :
    Fintype.card (Ca) + Fintype.card (Cb) = n := by
  have h (s : Fin n) : D.cuspVertex s = V ↔ D.cuspVertex s ≠ U :=
    ⟨fun he h => hn (h.symm.trans he),fun he =>
      (vertices D i j (fun h => hn (congrArg _ h)) hc _).resolve_left he⟩
  rw [Fintype.card_subtype,Fintype.card_subtype]
  simp only [h]
  rw [Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
