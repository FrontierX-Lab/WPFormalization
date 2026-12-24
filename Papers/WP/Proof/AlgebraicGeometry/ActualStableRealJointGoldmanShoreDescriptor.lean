import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleChamber
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanNativeReference
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberHalfWall
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativePhysicalAdjacentSides

/-! Combinatorics of a single cut of a genus zero reference. -/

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


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.CutTree
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

namespace Shore

private theorem indexedFiber_heq {A B : Type*} (f : A → B) {a b : B} (h : a = b)
    {x : {x // f x = a}} {y : {x // f x = b}} (he : x.val = y.val) : HEq x y := by
  subst b
  exact heq_of_eq (Subtype.ext he)

private def sideFibreTotal {n : ℕ} (D : MulticurveCutData n 1)
    (e : Fin 2 ≃ Fin D.components) : (Σ j : Fin 2, {d : Fin n // D.cuspVertex d = e j}) ≃ Fin n
      := by
  refine ⟨fun x => x.2.val,fun d => ⟨e.symm (D.cuspVertex d),⟨d,(e.apply_symm_apply _).symm⟩⟩,
    ?_,fun _ => rfl⟩
  rintro ⟨j,d⟩
  have h : e.symm (D.cuspVertex d.val) = j := by rw [d.property,e.symm_apply_apply]
  exact Sigma.ext h (indexedFiber_heq D.cuspVertex (congrArg e h) rfl)

theorem singleton_descriptor {n : ℕ}
    (D : MulticurveCutData n 1) (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + 1 + 1 = 0 + D.components)
    (hStable : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c)) :
    ∃ e : Fin 2 ≃ Fin D.components,
      (∀ i, e i = D.edgeVertex (0,i)) ∧ (∀ c, D.genus c = 0) ∧
      (∀ i, Fintype.card {d : Fin 1 × Fin 2 // D.edgeVertex d = e i} = 1) ∧
      (∀ i, 2 ≤ Fintype.card {j : Fin n // D.cuspVertex j = e i}) ∧
      Fintype.card {j : Fin n // D.cuspVertex j = e 0} +
      Fintype.card {j : Fin n // D.cuspVertex j = e 1} = n := by
  classical
  let u := D.edgeVertex (0,0)
  let v := D.edgeVertex (0,1)
  have hCover (c : Fin D.components) : c = u ∨ c = v := by
    have h := hConn.2 u (Finset.mem_univ u) c (Finset.mem_univ c)
    induction h with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy _ =>
      obtain ⟨_,_,e,h⟩ := hxy
      have he : e = 0 := Subsingleton.elim _ _
      subst e
      rcases h with hLeft | hRight
      · exact Or.inr hLeft.2.symm
      · exact Or.inl hRight.2.symm
  have hNe : u ≠ v := by
    intro he
    have hAll (c : Fin D.components) : c = u := (hCover c).elim id (fun hh => hh.trans he.symm)
    let e₀ : Fin D.components → Unit := fun _ => ()
    have hI : Function.Injective e₀ := fun a b _ => (hAll a).trans (hAll b).symm
    have hN := Fintype.card_le_of_injective e₀ hI
    simp only [Fintype.card_fin,Fintype.card_unit] at hN
    omega
  let f : Fin 2 → Fin D.components := fun i => D.edgeVertex (0,i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hNe h).elim
      · exact (hNe h.symm).elim
      · rfl
    · intro c
      exact (hCover c).elim (fun h => ⟨0,h.symm⟩) (fun h => ⟨1,h.symm⟩)
  let e := Equiv.ofBijective f hf
  have hCard : D.components = 2 := by
    have h := Fintype.card_congr e
    simpa only [Fintype.card_fin] using h.symm
  have hSum : (∑ c : Fin D.components,D.genus c) = 0 := by omega
  have hGen (c : Fin D.components) : D.genus c = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa only [hSum] using (Finset.single_le_sum (fun j _ => Nat.zero_le (D.genus j))
      (Finset.mem_univ c) : D.genus c ≤ ∑ i : Fin D.components,D.genus i)
  have hHalf (j : Fin 2) : Fintype.card {d : Fin 1 × Fin 2 // D.edgeVertex d = e j} = 1 := by
    let E : {d : Fin 1 × Fin 2 // D.edgeVertex d = e j} ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨(0,j),rfl⟩
      left_inv := fun d => by
        apply Subtype.ext
        have h₀ : d.val.1 = 0 := Subsingleton.elim _ _
        have h₁ : d.val.2 = j := by
          apply e.injective
          change D.edgeVertex (0,d.val.2) = e j
          simpa only [←h₀,Prod.eta] using d.property
        exact Prod.ext h₀.symm h₁.symm
      right_inv := fun _ => rfl }
    simpa only [Fintype.card_unit] using Fintype.card_congr E
  have hCuspMin (j : Fin 2) : 2 ≤ Fintype.card {d : Fin n // D.cuspVertex d = e j} := by
    have h := hStable (e j)
    rw [hGen] at h
    change _ < _ at h
    change 2 < 2 * 0 + Fintype.card ({d : Fin n // D.cuspVertex d = e j} ⊕
      {d : Fin 1 × Fin 2 // D.edgeVertex d = e j}) at h
    rw [Fintype.card_sum,hHalf j] at h
    omega
  let E := sideFibreTotal D e
  have hEnds := Fintype.card_congr E
  rw [Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_two] at hEnds
  exact ⟨e,fun _ => rfl,hGen,hHalf,hCuspMin,hEnds⟩

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
