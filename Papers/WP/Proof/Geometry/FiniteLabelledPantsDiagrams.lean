import Papers.WP.Proof.External.MulticurveCutIsomorphism
import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct

/-! A trivalent cut of a fixed labelled surface has a finite incidence
code. The code retains all marked cusps and both sides of every edge. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.MulticurveCutData

/-- Once every component has three flags, the number of vertex labels is
determined by the total number of cusp and edge flags. -/
abbrev LabelledPantsDiagram (n r : ℕ) :=
  (Fin n → Fin ((n + 2*r)/3)) × (Fin r × Fin 2 → Fin ((n + 2*r)/3))

def LabelledPantsDiagram.cut {n r : ℕ} (a : LabelledPantsDiagram n r) :
    MulticurveCutData n r where
  components := (n + 2*r)/3
  genus := fun _ => 0
  cuspVertex := a.1
  edgeVertex := a.2

/-- Every actual trivalent genus-zero descriptor occurs among the fixed
finite labelled diagrams, with all of its original incidences preserved. -/
theorem exists_labelled_pants_diagram {n r : ℕ} (D : MulticurveCutData n r)
    (hp : ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3) :
    ∃ a : LabelledPantsDiagram n r, Nonempty (D.Isomorphism a.cut) := by
  classical
  have hTotal : D.components * 3 = n + 2*r := by
    have hThree : D.boundaryCount = fun _ => 3 := funext (fun c => (hp c).2)
    simpa only [hThree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      using D.sum_boundaryCount
  have hDim : D.components = (n + 2*r)/3 := by omega
  let e := finCongr hDim
  let a : LabelledPantsDiagram n r := ⟨e ∘ D.cuspVertex,e ∘ D.edgeVertex⟩
  refine ⟨a,⟨{
    vertexEquiv := e
    flip := fun _ => false
    genus_eq := fun c => (hp c).1.symm
    cusp_eq := fun _ => rfl
    edge_eq := fun _ _ => rfl }⟩⟩

end WP.External.MulticurveCutData
