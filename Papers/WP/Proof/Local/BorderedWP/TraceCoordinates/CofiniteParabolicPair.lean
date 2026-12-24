import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CofiniteParabolicGap
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralTriple
import Papers.WP.Proof.Spectral.Funnel.UnframedPair.UnframedPairNormalization

/-! A generating pair of genuine parabolics in the actual cofinite group
has parabolic product in the orientation selecting the negative branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

open Set Function Matrix
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.UnframedPairProof WP.V5.Spectral.FunnelPingPongProof

local notation "q" => QuotientGroup.mk' (Subgroup.center SL(2,ℝ))

private theorem deck_trace_lower (R : SurfaceGroup) (A : SL(2,ℝ)) (hA : q A ∈ Deck R) :
    2 ≤ |Matrix.trace A.val| := by
  have : DiscreteTopology (Deck R) := R.property.1
  letI : IsCancelSMul (Deck R) ℍ := by
    apply WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order (Deck R)
    intro a ha
    obtain ⟨n,hn,he⟩ := ha.exists_pow_eq_one
    exact R.property.2 a n hn he
  by_contra! hT
  obtain ⟨z,hz⟩ := exists_fixedPoint_of_abs_trace_lt_two A hT
  let a : Deck R := ⟨q A,hA⟩
  have ha : a = 1 := IsCancelSMul.eq_one_of_smul (show a • z = z from hz)
  have h : q A = q 1 := (congrArg Subtype.val ha).trans (map_one q).symm
  rcases sl_mk_eq_sign A 1 h with rfl | he
  · norm_num at hT
  · rw [he,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,abs_neg] at hT
    norm_num at hT

private theorem product_inverse_trace_sum (A B : SL(2,ℝ)) :
    Matrix.trace (A*B).val + Matrix.trace (A*B⁻¹).val =
      Matrix.trace A.val * Matrix.trace B.val := by
  change Matrix.trace (A.val*B.val) + Matrix.trace (A.val*Matrix.adjugate B.val) = _
  simp [Matrix.trace_fin_two,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

private theorem projective_pair_images_closure (R : SurfaceGroup)
    (a b : Deck R) (hGen : Subgroup.closure {a,b} = ⊤)
    (A B : SL(2,ℝ)) (hA : q A = a.val) (hB : q B = b.val) :
    (Subgroup.closure {A,B}).map q = Deck R := by
  have h := congrArg (fun H : Subgroup (Deck R) => H.map (Deck R).subtype) hGen
  rw [MonoidHom.map_closure,Subgroup.map_top,Subgroup.range_subtype] at h
  rw [MonoidHom.map_closure]
  simpa only [Set.image_insert_eq,Set.image_singleton,hA,hB,Subgroup.coe_subtype] using h

private theorem closed_pair_negative_trace_eq_neg_two (R : CofiniteSurfaceGroup)
    (a b : Deck R.val) (hGen : Subgroup.closure {a,b} = ⊤)
    (A B : SL(2,ℝ)) (hA : q A = a.val) (hB : q B = b.val)
    (htA : Matrix.trace A.val = 2) (htB : Matrix.trace B.val = 2)
    (ht : Matrix.trace (A*B).val < 2) :
    Matrix.trace (A*B).val = -2 := by
  have hG : q (A*B) ∈ Deck R.val := by
    rw [map_mul,hA,hB]
    exact (a*b).property
  have hL := deck_trace_lower R.val (A*B) hG
  have hNeg : Matrix.trace (A*B).val ≤ -2 := by
    rcases le_abs.mp hL with h | h
    · exact (ht.not_ge h).elim
    · linarith
  let w := Real.sqrt (2 - Matrix.trace (A*B).val)
  have hwSq : w^2 = 2 - Matrix.trace (A*B).val := Real.sq_sqrt (by linarith)
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hw : 2 ≤ w := by nlinarith
  by_contra! he
  have hw' : 2 < w := by
    rcases lt_or_eq_of_le hw with h | h
    · exact h
    · rw [← h] at hwSq
      exact (he (by linarith)).elim
  have hwTr : Matrix.trace (A*B).val = 2 - w^2 := by linarith
  obtain ⟨C,hC⟩ := unframed_pair_group_normalization A B w (zero_lt_two.trans hw') htA htB hwTr
  have hGroup : (Deck R.val).map (MulAut.conj (q C)).toMonoidHom = (sourcePSLHom w).range := by
    calc
      _ = ((Subgroup.closure {A,B}).map (MulAut.conj C).toMonoidHom).map q := by
        rw [← projective_pair_images_closure R.val a b hGen A B hA hB, Subgroup.map_map, Subgroup.map_map]
        congr 1
      _ = _ := by rw [hC,sourcePSLHom_range]; rfl
  exact R.property.2 (noncofinite_of_open_parabolic_pair R.val w hw' (q C) hGroup)

/-- For the actual cofinite generating pair, at least one allowed orientation of
the second primitive cusp gives the parabolic product with trace minus two. -/
theorem cofinite_pair_has_parabolic_product (R : CofiniteSurfaceGroup)
    (a b : Deck R.val) (hGen : Subgroup.closure {a,b} = ⊤) (hNon : ¬Commute a b)
    (A B : SL(2,ℝ)) (hA : q A = a.val) (hB : q B = b.val)
    (htA : Matrix.trace A.val = 2) (htB : Matrix.trace B.val = 2) :
    Matrix.trace (A*B).val = -2 ∨ Matrix.trace (A*B⁻¹).val = -2 := by
  have hC : ¬Commute A B := by
    intro h
    apply hNon
    apply Subtype.ext
    have he := (h.map q).eq
    rwa [hA,hB] at he
  have hTraceNe : Matrix.trace (A*B).val ≠ 2 := by
    intro he
    have hAbs : |Matrix.trace (A*B).val| = 2 := by rw [he]; norm_num
    have h := trace_mul_neg_of_trace_two_pair A B htA htB hAbs hC
    linarith
  rcases lt_or_gt_of_ne hTraceNe with ht | ht
  · exact Or.inl (closed_pair_negative_trace_eq_neg_two R a b hGen A B hA hB htA htB ht)
  · have hsum := product_inverse_trace_sum A B
    rw [htA,htB] at hsum
    have hG : Subgroup.closure {a,b⁻¹} = ⊤ := by
      have hS : ({a,b} : Set (Deck R.val)) ⊆ Subgroup.closure {a,b⁻¹} := by
        intro x hx
        rcases hx with hx | hx
        · change x = a at hx
          rw [hx]
          exact Subgroup.subset_closure (Or.inl rfl)
        · change x = b at hx
          rw [hx]
          change b ∈ Subgroup.closure {a,b⁻¹}
          simpa only [inv_inv] using (Subgroup.closure {a,b⁻¹}).inv_mem
            (Subgroup.subset_closure (Or.inr rfl) : b⁻¹ ∈ Subgroup.closure {a,b⁻¹})
      apply top_unique
      calc
        ⊤ = Subgroup.closure {a,b} := hGen.symm
        _ ≤ _ := (Subgroup.closure_le _).mpr hS
    exact Or.inr (closed_pair_negative_trace_eq_neg_two R a b⁻¹ hG A B⁻¹ hA
      (by rw [map_inv,hB]; rfl) htA ((Uniqueness.trace_inv B).trans htB) (by linarith))

#print axioms cofinite_pair_has_parabolic_product

end WP.V5.Local.BorderedWP.TraceCoordinates
