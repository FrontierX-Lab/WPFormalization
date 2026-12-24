import Papers.WP.Proof.Geometry.HyperbolicSmallDisplacement

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis
open HyperbolicModel HyperbolicModel.Axial Classification AxisClassification
open HyperbolicCollar

/-- Both signs of a trace-boundary element have an actual triangular frame. -/
theorem exists_signed_unipotent_frame (A : SL(2, ℝ)) (hA : |Matrix.trace A.val|=2) :
    ∃ P : SL(2, ℝ), ∃ s : ℝ,
      inFrame P A=unipotent s ∨ inFrame P A= -unipotent s := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp hA with ht | ht
  · obtain ⟨P, s, h⟩ := normal_form_trace_two A ht
    refine ⟨P,s,Or.inl ?_⟩
    rw [h, inFrame_conjugate]
  · have ht' : Matrix.trace (-A).val=2 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, ht]
      norm_num
    obtain ⟨P,s,h⟩ := normal_form_trace_two (-A) ht'
    have h' : A= -(P*unipotent s*P⁻¹) := by
      simpa only [neg_neg] using congrArg Neg.neg h
    refine ⟨P,s,Or.inr ?_⟩
    rw [h', inFrame_neg, inFrame_conjugate]

/-- The parabolic calculation only needs a trace bound for the actual group
products that occur in it. -/
theorem commute_parabolic_of_trace_bounds_of_nonelliptic (Γ : Subgroup SL(2, ℝ))
    (hTrace : ∀ C ∈ Γ, 2 ≤ |Matrix.trace C.val|) (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ)
    (htA : |Matrix.trace A.val|=2) (htB : |Matrix.trace B.val|=2)
    (hcomm : |Matrix.trace (A*B*A⁻¹*B⁻¹).val-2| < 16/225) : Commute A B := by
  obtain ⟨P,s,hform⟩ := exists_signed_unipotent_frame A htA
  let Γ' := conjugatedGroup Γ P
  let A' := inFrame P A
  let B' := inFrame P B
  have hA' : A' ∈ Γ' := inFrame_mem Γ P A hA
  have hB' : B' ∈ Γ' := inFrame_mem Γ P B hB
  have hc : A' 1 0=0 := by
    rcases hform with h | h
    · change inFrame P A 1 0=0
      rw [h]
      rfl
    · change inFrame P A 1 0=0
      rw [h]
      change -(0:ℝ)=0
      norm_num
  have he : A' 0 0=A' 1 1 := by
    rcases hform with h | h
    · change inFrame P A 0 0=inFrame P A 1 1
      rw [h]
      rfl
    · change inFrame P A 0 0=inFrame P A 1 1
      rw [h]
      change -(1:ℝ)= -1
      rfl
  have htB' : (Matrix.trace B'.val)^2=4 := by
    change (Matrix.trace (inFrame P B).val)^2=4
    rw [trace_inFrame, ← sq_abs, htB]
    norm_num
  have hcomm' : |Matrix.trace (A'*B'*A'⁻¹*B'⁻¹).val-2| < 4 := by
    have hn : (16/225:ℝ) < 4 := by norm_num
    apply lt_trans _ hn
    change |Matrix.trace (inFrame P A*inFrame P B*(inFrame P A)⁻¹*(inFrame P B)⁻¹).val-2| < _
    rwa [inFrame_commutator, trace_inFrame]
  apply commute_of_inFrame P A B
  have hTrace' (C : SL(2, ℝ)) (hC : C ∈ Γ') : 2 ≤ |Matrix.trace C.val| := by
    have ht := hTrace (P*C*P⁻¹) hC
    rwa [trace_conjugate] at ht
  exact commute_parabolic_of_small_defect A' B' hc he htB'
    (hTrace' _ (Γ'.mul_mem hA' hB'))
    (hTrace' _ (Γ'.mul_mem (Γ'.inv_mem hA') hB')) hcomm'

theorem commute_parabolic_of_trace_bounds (Γ : Subgroup SL(2, ℝ))
    [IsCancelSMul Γ ℍ] (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ)
    (htA : |Matrix.trace A.val|=2) (htB : |Matrix.trace B.val|=2)
    (hcomm : |Matrix.trace (A*B*A⁻¹*B⁻¹).val-2| < 16/225) : Commute A B :=
  commute_parabolic_of_trace_bounds_of_nonelliptic Γ (abs_trace_ge_two_of_mem Γ)
    A B hA hB htA htB hcomm

/-- The half-unit threshold at `i` holds for discrete real matrix groups
all of whose elements have nonelliptic trace. -/
theorem commute_of_small_displacement_I_of_nonelliptic (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (hTrace : ∀ C ∈ Γ, 2 ≤ |Matrix.trace C.val|)
    (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ)
    (hdA : dist UpperHalfPlane.I (A • UpperHalfPlane.I) < 1/2)
    (hdB : dist UpperHalfPlane.I (B • UpperHalfPlane.I) < 1/2) : Commute A B := by
  have hTraceNe (C : SL(2, ℝ)) (hC : C ∈ Γ) : Matrix.trace C.val ≠ 0 := by
    have h := hTrace C hC
    intro hz
    rw [hz, abs_zero] at h
    norm_num at h
  have hHyper (C D : SL(2, ℝ)) (hC : C ∈ Γ) (hD : D ∈ Γ)
      (hh : 2 < |Matrix.trace C.val|)
      (hCd : dist UpperHalfPlane.I (C • UpperHalfPlane.I) < 1/2)
      (hDd : dist UpperHalfPlane.I (D • UpperHalfPlane.I) < 1/2) : Commute C D :=
    commute_hyperbolic_of_trace_bounds_of_trace_ne_zero Γ hTraceNe C D hC hD hh
      (trace_square_bound_of_displacement C hCd).le
      (trace_defect_lt_of_displacement C D (hTrace C hC) (hTrace D hD) hCd hDd)
  rcases lt_or_eq_of_le (hTrace A hA) with hhA | htA
  · exact hHyper A B hA hB hhA hdA hdB
  rcases lt_or_eq_of_le (hTrace B hB) with hhB | htB
  · exact (hHyper B A hB hA hhB hdB hdA).symm
  exact commute_parabolic_of_trace_bounds_of_nonelliptic Γ hTrace A B hA hB htA.symm htB.symm
    (trace_defect_lt_of_displacement A B (hTrace A hA) (hTrace B hB) hdA hdB)

/-- The original half-unit threshold, including parabolic, hyperbolic,
identity, inverse and central-sign cases, at the actual point `i`. -/
theorem commute_of_small_displacement_I (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ)
    (hdA : dist UpperHalfPlane.I (A • UpperHalfPlane.I) < 1/2)
    (hdB : dist UpperHalfPlane.I (B • UpperHalfPlane.I) < 1/2) : Commute A B :=
  commute_of_small_displacement_I_of_nonelliptic Γ (abs_trace_ge_two_of_mem Γ)
    A B hA hB hdA hdB

/-- The same half-unit bound at any actual point, allowing central signs. -/
theorem commute_of_small_displacement_of_nonelliptic (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (hTrace : ∀ C ∈ Γ, 2 ≤ |Matrix.trace C.val|)
    (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (z : ℍ)
    (hdA : dist z (A • z) < 1/2) (hdB : dist z (B • z) < 1/2) : Commute A B := by
  let P := z.toSL2R
  let Γ' := conjugatedGroup Γ P
  let : DiscreteTopology Γ' := conjugatedGroup_discrete Γ P
  apply commute_of_inFrame P A B
  have hTrace' (C : SL(2, ℝ)) (hC : C ∈ Γ') : 2 ≤ |Matrix.trace C.val| := by
    have ht := hTrace (P*C*P⁻¹) hC
    rwa [trace_conjugate] at ht
  apply commute_of_small_displacement_I_of_nonelliptic Γ' hTrace' (inFrame P A) (inFrame P B)
    (inFrame_mem Γ P A hA) (inFrame_mem Γ P B hB)
  · rwa [dist_I_inFrame]
  · rwa [dist_I_inFrame]

/-- An explicit Margulis lemma for the same actual SL action: two deck
transformations moving the same actual point by less than `1/2` commute.
No compactness, finite area, primitive, or thin-part hypothesis is assumed. -/
theorem commute_of_small_displacement (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (z : ℍ)
    (hdA : dist z (A • z) < 1/2) (hdB : dist z (B • z) < 1/2) : Commute A B :=
  commute_of_small_displacement_of_nonelliptic Γ (abs_trace_ge_two_of_mem Γ)
    A B hA hB z hdA hdB

/-- The same conclusion inside the actual subgroup, with literal deck elements. -/
theorem deck_commute_of_small_displacement (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b : Γ) (z : ℍ)
    (ha : dist z ((a : SL(2, ℝ)) • z) < 1/2)
    (hb : dist z ((b : SL(2, ℝ)) • z) < 1/2) : Commute a b := by
  apply Subtype.ext
  exact (commute_of_small_displacement Γ a b a.property b.property z ha hb).eq

/-- Literal original packing scale `2 * epsilon`, with no change of constant. -/
theorem deck_commute_of_lt_two_epsilon (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b : Γ) (z : ℍ)
    (ha : dist z ((a : SL(2, ℝ)) • z) < 2 * WP.External.HyperbolicPacking.epsilon)
    (hb : dist z ((b : SL(2, ℝ)) • z) < 2 * WP.External.HyperbolicPacking.epsilon) :
    Commute a b := by
  apply deck_commute_of_small_displacement Γ a b z
  · simpa only [WP.External.HyperbolicPacking.epsilon, show (2:ℝ)*(1/4)=1/2 by norm_num] using ha
  · simpa only [WP.External.HyperbolicPacking.epsilon, show (2:ℝ)*(1/4)=1/2 by norm_num] using hb

/-- The subgroup generated by the actual small movers is abelian. -/
theorem small_mover_closure_commutative (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (z : ℍ) :
    IsMulCommutative (Subgroup.closure {a : Γ | dist z ((a : SL(2, ℝ)) • z) < 1/2}) :=
  Subgroup.isMulCommutative_closure fun a ha b hb _ =>
    deck_commute_of_small_displacement Γ a b z ha hb

end WP.Geometry.HyperbolicMargulis
