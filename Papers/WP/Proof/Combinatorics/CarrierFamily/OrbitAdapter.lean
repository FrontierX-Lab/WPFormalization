import Papers.WP.Proof.Combinatorics.CarrierFamily.Normalization

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
universe u v w z
namespace WP.V5.Stage1.CarrierFamily
open WP.External WP.V5.Stage1.CarrierCut WP.Task2.CoefficientsWindows
open scoped BigOperators

/-- SAME actual two-root orbit cut: original normal topology fields provide
all Euler/stability/connectedness hypotheses, and genus loss is produced.
This is a cut KERNEL dictionary; no original class integral is asserted. -/
theorem actual_two_root_orbit_cut_dictionary
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} (o : T.Orbit g n r)
    (c1 c2 : Fin (T.cut o).components) (hne : c1 ≠ c2)
    (hCover : ∀ e : Fin r,
      (T.cut o).edgeVertex (e,0) ∈ ({c1,c2} : Finset (Fin (T.cut o).components)) ∨
        (T.cut o).edgeVertex (e,1) ∈ ({c1,c2} : Finset (Fin (T.cut o).components)))
    (hn : 1 ≤ n) (hParent : Stable g n) :
    let D := T.cut o
    (∑ v ∈ outsideVertices D {c1,c2}, D.genus v)+
      (D.genus c1+D.genus c2+carrierSlots D {c1,c2}+1-
        ((D.internalEdges {c1,c2}).card+(outsideVertices D {c1,c2}).card+2))=g ∧
    ∀ (x : Fin r → ℝ), (∀ e, 0 ≤ x e) →
    labeledFamilyCutVolume D P G g {c1,c2} x=
      ((n : ℝ)*(2*Real.pi^2)^(((D.internalEdges {c1,c2}).card : ℤ)-(carrierSlots D {c1,c2} : ℤ)) /
        (((cuspCount D c1).factorial : ℝ)*((cuspCount D c2).factorial : ℝ))) *
      ((wpVolume G (D.genus c1) (D.boundaryCount c1) (D.boundaryLengths x c1) /
        (2*Real.pi^2)^(dimension (D.genus c1) (D.boundaryCount c1))) *
       (wpVolume G (D.genus c2) (D.boundaryCount c2) (D.boundaryLengths x c2) /
        (2*Real.pi^2)^(dimension (D.genus c2) (D.boundaryCount c2)))) *
      ((∏ i, BoundaryGraph.boundaryCoefficient P G (genera D (outsideVertices D {c1,c2}) i)
        (slots D (outsideVertices D {c1,c2}) i) (lengths D (outsideVertices D {c1,c2}) x i)
        (cusps D (outsideVertices D {c1,c2}) i)) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  classical
  dsimp only
  refine ⟨?_,?_⟩
  · simpa only [Finset.sum_pair hne,Finset.card_pair hne] using
      outside_genus_add_deficit (T.cut o) {c1,c2} g (T.cut_connected o) (T.cut_euler o) hCover
  · intro x hx
    exact actual_two_root_cut_coefficient_normalization (T.cut o) P G g c1 c2 hne
      (T.cut_euler o) hCover (T.cut_stable o) hn hParent x hx

end WP.V5.Stage1.CarrierFamily
