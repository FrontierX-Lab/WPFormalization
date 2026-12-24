import Papers.WP.Proof.External.MulticurveCutData
import Papers.WP.Proof.Local.V5SlotPatterns

/-! Finite slot records of a distinguished ACTUAL cut component, before its
geometric realization is coupled. The side labelling is the complete incidence
bijection, not merely an injection or a numeric equal-cardinality witness. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.CutSlot
open WP.External

abbrev CarrierSide {n r : ℕ} (D : MulticurveCutData n r) (c : Fin D.components) :=
  {q : Fin r × Fin 2 // D.edgeVertex q=c}

variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

def edgeOf (i : Fin k) : Fin r := (lab i).val.1

def oppositeVertex (i : Fin k) : Fin D.components :=
  D.edgeVertex ((lab i).val.1,(lab i).val.2.rev)

def selfEdges : Finset (Fin r) := Finset.univ.filter (fun e => ∀ b : Fin 2, D.edgeVertex (e,b)=c)

def pairFiber (e : Fin r) : Finset (Fin k) := Finset.univ.filter (fun i => edgeOf D c lab i=e)

def outerFiber (v : Fin D.components) : Finset (Fin k) :=
  Finset.univ.filter (fun i => oppositeVertex D c lab i=v)

def outsideVertices : Finset (Fin D.components) :=
  Finset.univ.filter (fun v => v ≠ c ∧ (outerFiber D c lab v).Nonempty)

def pairs : Finset (Finset (Fin k)) := (selfEdges D c).image (pairFiber D c lab)

def blocks : Finset (Finset (Fin k)) := (outsideVertices D c lab).image (outerFiber D c lab)

@[simp] lemma mem_selfEdges (e : Fin r) : e ∈ selfEdges D c ↔ ∀ b : Fin 2, D.edgeVertex (e,b)=c := by
  simp only [selfEdges,Finset.mem_filter,Finset.mem_univ,true_and]

@[simp] lemma mem_pairFiber (e : Fin r) (i : Fin k) : i ∈ pairFiber D c lab e ↔ edgeOf D c lab i=e := by
  simp only [pairFiber,Finset.mem_filter,Finset.mem_univ,true_and]

@[simp] lemma mem_outerFiber (v : Fin D.components) (i : Fin k) :
    i ∈ outerFiber D c lab v ↔ oppositeVertex D c lab i=v := by
  simp only [outerFiber,Finset.mem_filter,Finset.mem_univ,true_and]

@[simp] lemma mem_outsideVertices (v : Fin D.components) :
    v ∈ outsideVertices D c lab ↔ v ≠ c ∧ (outerFiber D c lab v).Nonempty := by
  simp only [outsideVertices,Finset.mem_filter,Finset.mem_univ,true_and]

end WP.V5.Local.CutSlot
