import Papers.WP.Proof.External.MulticurveCutData
import Papers.WP.Proof.Statements.Basic

/-! A connected stable one-waist description of a four-ended sphere
has exactly two pairs of pants and two marked ends on each side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open WP WP.External

namespace WP.V5.BoundaryRelabelProposal

private theorem indexedFiber_heq {A B : Type*} (f : A → B) {a b : B} (h : a = b)
    {x : {x // f x = a}} {y : {x // f x = b}} (he : x.val = y.val) : HEq x y := by
  subst b
  exact heq_of_eq (Subtype.ext he)

private def original_cusp_fibre_total_equiv (D : MulticurveCutData 4 1)
    (e : Fin 2 ≃ Fin D.components) : (Σ j : Fin 2, {d : Fin 4 // D.cuspVertex d = e j}) ≃ Fin 4 := by
  refine ⟨fun x => x.2.val,fun d => ⟨e.symm (D.cuspVertex d),⟨d,(e.apply_symm_apply _).symm⟩⟩,
    ?_,fun _ => rfl⟩
  rintro ⟨j,d⟩
  have h : e.symm (D.cuspVertex d.val) = j := by rw [d.property,e.symm_apply_apply]
  exact Sigma.ext h (indexedFiber_heq D.cuspVertex (congrArg e h) rfl)

/-- The original single ordered seam labels the two genus-zero vertices,
and their literal marked cusp fibres each contain two ends. -/
theorem four_ended_singleton_cut_descriptor
    (D : MulticurveCutData 4 1) (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components,D.genus c)+1+1 = 0+D.components)
    (hStable : ∀ c : Fin D.components, Stable (D.genus c) (D.boundaryCount c)) :
    ∃ e : Fin 2 ≃ Fin D.components,
      (∀ i, e i = D.edgeVertex (0,i)) ∧ (∀ c, D.genus c = 0) ∧
      ∀ i, Fintype.card {j : Fin 4 // D.cuspVertex j = e i} = 2 := by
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
    have hI : Injective e₀ := fun a b _ => (hAll a).trans (hAll b).symm
    have hN := Fintype.card_le_of_injective e₀ hI
    simp only [Fintype.card_fin,Fintype.card_unit] at hN
    omega
  let f : Fin 2 → Fin D.components := fun i => D.edgeVertex (0,i)
  have hf : Bijective f := by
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
  refine ⟨e,fun _ => rfl,hGen,fun i => ?_⟩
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
  have hCuspMin (j : Fin 2) : 2 ≤ Fintype.card {d : Fin 4 // D.cuspVertex d = e j} := by
    have h := hStable (e j)
    rw [hGen] at h
    change _ < _ at h
    change 2 < 2 * 0 + Fintype.card ({d : Fin 4 // D.cuspVertex d = e j} ⊕
      {d : Fin 1 × Fin 2 // D.edgeVertex d = e j}) at h
    rw [Fintype.card_sum,hHalf j] at h
    omega
  let E := original_cusp_fibre_total_equiv D e
  have hEnds := Fintype.card_congr E
  rw [Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_two] at hEnds
  have h0 := hCuspMin (0 : Fin 2)
  have h1 := hCuspMin (1 : Fin 2)
  fin_cases i
  · change Fintype.card {j : Fin 4 // D.cuspVertex j = e 0} = 2
    omega
  · change Fintype.card {j : Fin 4 // D.cuspVertex j = e 1} = 2
    omega

/-- Two original four-ended singleton cuts have matching cofinite cusp
labels after a literal permutation within the corresponding side fibres. -/
theorem four_ended_cusp_fibre_matching_permutation (D E : MulticurveCutData 4 1)
    (u : Fin 2 ≃ Fin D.components) (v : Fin 2 ≃ Fin E.components)
    (hD : ∀ i, Fintype.card {j : Fin 4 // D.cuspVertex j = u i} = 2)
    (hE : ∀ i, Fintype.card {j : Fin 4 // E.cuspVertex j = v i} = 2) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ j, v (u.symm (D.cuspVertex j)) = E.cuspVertex (σ j) := by
  let f (i : Fin 2) : {j : Fin 4 // D.cuspVertex j = u i} ≃ {j : Fin 4 // E.cuspVertex j = v i} :=
    Fintype.equivOfCardEq ((hD i).trans (hE i).symm)
  let σ := (original_cusp_fibre_total_equiv D u).symm.trans
    ((Equiv.sigmaCongrRight f).trans (original_cusp_fibre_total_equiv E v))
  exact ⟨σ,fun j => (f (u.symm (D.cuspVertex j)) ⟨j,(u.apply_symm_apply _).symm⟩).property.symm⟩

#print axioms four_ended_singleton_cut_descriptor
#print axioms four_ended_cusp_fibre_matching_permutation

end WP.V5.BoundaryRelabelProposal
