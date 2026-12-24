import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Transition
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.SpinePath
import Mathlib.Data.List.Induction

/-! Every normalized chart of the actual finite or infinite Code is a fixed
finite product read from that address. Invalid addresses only totalize the
formula; no additional tree vertices enter the actual group. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.SideDevelopment
open WP.V5.Local WP.V5.Brownian.BC.Geometry

def addressCentre (c : Code) (p : List Bool) (j : Fin 3) : ℝ := by
  classical
  exact if h : ValidAddress c p then vertexCentre c (addressVertex c p h) j else 0

def childSide (b : Bool) : Fin 3 := if b then 2 else 1

def addressDevelopment (c : Code) (p : List Bool) : PSL2 :=
  p.reverseRecOn
    (developingStep 0 0 (vertexCentre c (rootVertex c) 0 + addressCentre c [] 0))
    (fun q b a => a * developingStep (childSide b) 0
      (addressCentre c q (childSide b) + addressCentre c (q++[b]) 0))

theorem addressCentre_eq (c : Code) (p : List Bool) (h : ValidAddress c p) (j : Fin 3) :
    addressCentre c p j = vertexCentre c (addressVertex c p h) j := by
  rw [addressCentre,dite_eq_left h]

theorem validAddress_of_snoc {c : Code} {p : List Bool} {b : Bool}
    (h : ValidAddress c (p++[b])) : ValidAddress c p := by
  cases ht : trace c p with
  | none => simp [ValidAddress,FirstCut.trace_append_one,ht] at h
  | some q => simp [ValidAddress,ht]

theorem actual_chart_eq_addressDevelopment {c : Code} (D : DevelopingAtlas c)
    (p : List Bool) (h : ValidAddress c p) :
    D.chart (addressVertex c p h) = addressDevelopment c p := by
  induction p using List.reverseRecOn with
  | nil =>
    have ha : AdjacentSides c (rootVertex c) 0 (addressVertex c [] h) 0 :=
      ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    rw [chart_step D _ _ _ _ ha,D.root_chart,one_mul]
    simp only [addressDevelopment,List.reverseRecOn_nil,addressCentre_eq c [] h]
  | append_singleton p b ih =>
    have hp := validAddress_of_snoc h
    have ha : AdjacentSides c (addressVertex c p hp) (childSide b)
        (addressVertex c (p++[b]) h) 0 :=
      ⟨rfl,p++[b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩
    rw [chart_step D _ _ _ _ ha,ih hp]
    simp only [addressDevelopment,List.reverseRecOn_concat,
      addressCentre_eq c p hp,addressCentre_eq c (p++[b]) h]

theorem actual_charts_unique {c : Code} (D E : DevelopingAtlas c) : D.chart = E.chart := by
  funext v
  rcases v with ⟨p,h⟩
  cases p with
  | none => exact D.root_chart.trans E.root_chart.symm
  | some p =>
    exact (actual_chart_eq_addressDevelopment D p h).trans
      (actual_chart_eq_addressDevelopment E p h).symm

theorem actual_foldGenerator_unique {c : Code} (D E : DevelopingAtlas c) (v : Vertex c) :
    foldGenerator D v = foldGenerator E v := by
  simp only [foldGenerator,actual_charts_unique D E]

theorem actual_holonomyGroup_unique {c : Code} (D E : DevelopingAtlas c) :
    holonomyGroup D = holonomyGroup E := by
  simp only [holonomyGroup,actual_foldGenerator_unique D E]

end WP.V5.Brownian.BC.SideDevelopment
