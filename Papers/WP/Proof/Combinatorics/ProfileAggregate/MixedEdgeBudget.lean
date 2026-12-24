import Papers.WP.Proof.Combinatorics.ProfileAggregate.Exponent

/-! An annular root may mark one genuine edge wholly outside the distinguished
nonannular carrier. Its two exterior half-sides enter the existing degree
and Euler bookkeeping together. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Classical

namespace WP.V5.Stage1.ProfileAggregate
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.CarrierCut WP.V5.Stage1.ProfilePower
open WP.V5.Stage1.ActualBoundaryGraph

variable {n r q u v w : ℕ}

theorem carrierSlots_add_one_eq_rank_add_internal (D : MulticurveCutData n r)
    (U : Finset (Fin D.components)) (e : Fin r)
    (hOutside : D.edgeVertex (e,0) ∉ U ∧ D.edgeVertex (e,1) ∉ U)
    (hCover : ∀ f : Fin r, f ≠ e → D.edgeVertex (f,0) ∈ U ∨ D.edgeVertex (f,1) ∈ U) :
    carrierSlots D U + 1 = r + (D.internalEdges U).card := by
  have hN : (∑ f : Fin r, if f = e then 0 else 1) + 1 = r := by
    have hOnes : (∑ f : Fin r, ((if f = e then 0 else 1) + (if f = e then 1 else 0))) = r := by
      have he (f : Fin r) : (if f = e then 0 else 1) + (if f = e then 1 else 0) = 1 := by
        split_ifs <;> rfl
      simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]
    simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hOnes
  have hS : carrierSlots D U =
      (∑ f : Fin r, if f = e then 0 else 1) + (D.internalEdges U).card := by
    calc
      _ = ∑ f : Fin r, ((if D.edgeVertex (f,0) ∈ U then 1 else 0) +
          (if D.edgeVertex (f,1) ∈ U then 1 else 0)) := by
        simp only [carrierSlots,Finset.card_eq_sum_ones,Finset.sum_filter,
          Fintype.sum_prod_type,Fin.sum_univ_two]
      _ = ∑ f : Fin r, ((if f = e then 0 else 1) +
          (if D.edgeVertex (f,0) ∈ U ∧ D.edgeVertex (f,1) ∈ U then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : f = e
        · subst f
          simp [hOutside.1,hOutside.2]
        · rcases hCover f hf with hl | hr
          · by_cases h : D.edgeVertex (f,1) ∈ U <;> simp [hf,hl,h]
          · by_cases h : D.edgeVertex (f,0) ∈ U <;> simp [hf,hr,h]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [MulticurveCutData.internalEdges,Finset.card_eq_sum_ones,Finset.sum_filter]
  omega

/-- At one marked exterior edge, the true outside degree budget contains its
two half-sides. The remaining edges have their literal original incidences. -/
theorem mixed_outside_degree_budget (S : CutSkeleton r q) (U : Finset (Fin q))
    (o : Fin (Finset.univ \ U).card ≃ Fin (u+v+w))
    (hCaps : capDegreesOf S U o = capDegrees u v)
    (e : Fin r) (hOutside : S.edgeVertex (e,0) ∉ U ∧ S.edgeVertex (e,1) ∉ U)
    (hCover : ∀ f : Fin r, f ≠ e → S.edgeVertex (f,0) ∈ U ∨ S.edgeVertex (f,1) ∈ U) :
    (∑ i, stableDegreesOf S U o i) + u + 2*v + 2*(S.emptyCuspData.internalEdges U).card =
      carrierSlots S.emptyCuspData U + 2 := by
  have hRank := carrierSlots_add_one_eq_rank_add_internal S.emptyCuspData U e hOutside hCover
  have hp : (∑ i, capDegreesOf S U o i) + (∑ i, stableDegreesOf S U o i) =
      ∑ j, orderedDegrees S U o j := by
    conv_rhs => rw [Fin.sum_univ_add]
    rfl
  rw [hCaps,capDegrees_sum] at hp
  have he : (∑ j, orderedDegrees S U o j) = ∑ j, outsideDegrees S U j :=
    Equiv.sum_comp o.symm (outsideDegrees S U)
  have ho : (∑ j, outsideDegrees S U j) =
      ∑ i ∈ outsideVertices S.emptyCuspData U, slotCount S.emptyCuspData i := by
    change (∑ j, S.degree (outsideEnum U j).val) = _
    rw [sum_outside]
    exact Finset.sum_congr rfl (fun i _ => degree_eq_slotCount S i)
  have ht := sum_partition S.emptyCuspData U (slotCount S.emptyCuspData)
  rw [sum_slots S.emptyCuspData,← carrierSlots_eq_sum S.emptyCuspData U] at ht
  omega

/-- The mixed outside-edge cut has maximal power two exactly at the planar
tree profile without two-ended caps or internal carrier edges. All other
profiles have at most the linear power required in W.4(ii). -/
theorem mixed_nonleading_source_exponent_le_one
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hU : U.card = 1)
    (h : Fin q → ℕ) (p : ProfileIndex (Finset.univ \ U).card)
    (e : Fin r) (hOutside : S.edgeVertex (e,0) ∉ U ∧ S.edgeVertex (e,1) ∉ U)
    (hCover : ∀ f : Fin r, f ≠ e → S.edgeVertex (f,0) ∈ U ∨ S.edgeVertex (f,1) ∈ U)
    (hw : 1 ≤ p.stable)
    (hNonleading : ¬ ((∑ i ∈ U,h i) = 0 ∧ p.two = 0 ∧ p.stable = 1 ∧
      (S.emptyCuspData.internalEdges U).card = 0 ∧ carrierSlots S.emptyCuspData U = p.one)) :
    sourceExponent S U h p ≤ 1 := by
  have hRank := carrierSlots_add_one_eq_rank_add_internal S.emptyCuspData U e hOutside hCover
  have hq := source_component_count U p.order
  have hc := connected_components_le S.emptyCuspData hS
  change q ≤ r+1 at hc
  unfold sourceExponent
  omega

end WP.V5.Stage1.ProfileAggregate
