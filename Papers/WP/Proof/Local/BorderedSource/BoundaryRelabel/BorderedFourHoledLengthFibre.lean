import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TwistTraceCriticalFibres
import Papers.WP.Proof.Local.BorderedSource.ReferenceNonperipheralAxes
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The physical length of the opposite actual cuff on a marked
four-holed support comes from its literal two-crossing holonomy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

open scoped UpperHalfPlane MatrixGroups Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.V5.Stage1.CoherentLift
open WP.V5.RootedHolonomy.PositiveFrame
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicThin (commute_diagonal_matrices)

namespace WP.V5.BoundaryRelabelProposal

/-- The two genuinely crossed side words have both off-diagonal trace
coefficients nonzero in the actual frame. -/
theorem separating_twist_crossed_length_fibre_matrices
    {R : CofiniteSurfaceGroup} {n : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : PSLAxis R.val) (E : CutSides A)
    (rho : BorderedWP.MarkedRepresentation P₀ L) (tau : ℝ → Representation R)
    (P : SL(2,ℝ)) (hP : NormalizesImageAxis rho.val A.deck P)
    (hTw : ∀ t, ∃ F, SeparatingTwistRelation E rho.val (tau t) F t)
    (b y z : Deck R.val) (hyz : y*z = b)
    (hy : y ∈ componentStabilizer A E.left)
    (hz : z ∈ componentStabilizer A E.right)
    (hY : ¬ Commute A.deck y) (hZ : ¬ Commute A.deck z)
    (hAxial : ∀ t, IsAxial ((tau t).hom b)) :
    ∃ U V : SL(2, ℝ), U 1 0 * V 0 1 ≠ 0 ∧ U 0 1 * V 1 0 ≠ 0 ∧
      (∀ t : ℝ, 2 < |Matrix.trace (U * diagonal t * V * (diagonal t)⁻¹).val|) ∧
      ∀ t : ℝ, physicalLength ((tau t).hom b) =
        translationLength (U * diagonal t * V * (diagonal t)⁻¹) := by
  let a := A.deck
  let ℓ := physicalLength (rho.val.hom a)
  let Γ := rho.val.hom.range
  let : DiscreteTopology Γ := rho.property.discrete
  let L₀ := classicalLift Γ rho.property.torsionFree
  let : DiscreteTopology L₀.group := lift_discrete Γ L₀
  let G := conjugatedGroup L₀.group P
  let : DiscreteTopology G := conjugatedGroup_discrete L₀.group P
  let R₀ (c : Deck R.val) : Γ := ⟨rho.val.hom c,⟨c,rfl⟩⟩
  let s (c : Deck R.val) : L₀.group := L₀.equivalence.symm (R₀ c)
  let M (c : Deck R.val) : SL(2,ℝ) := P⁻¹ * (s c : SL(2,ℝ)) * P
  have hMFrame (c) : P * M c * P⁻¹ = (s c : SL(2,ℝ)) := by dsimp only [M]; group
  have hMem (c) : M c ∈ G := by
    exact (mem_conjugatedGroup _ _ _).mpr ((hMFrame c).symm ▸ (s c).property)
  have hProj (c) : projectInFrame P (M c) = rho.val.hom c := by
    change project (P*M c*P⁻¹) = _
    rw [hMFrame]
    change (QuotientGroup.mk (s c : SL(2,ℝ)) : PSL2) = _
    rw [L₀.projects]
    change (L₀.equivalence (L₀.equivalence.symm (R₀ c)) : PSL2) = _
    rw [L₀.equivalence.apply_symm_apply]
  have hDiag (t) : projectInFrame P (diagonal t) = physicalAxisTranslation P t := rfl
  have hSame : project (diagonal ℓ) = project (M a) := by
    apply (MulAut.conj (project P)).injective
    rw [← projectInFrame_eq,← projectInFrame_eq,hDiag,hProj]
    exact hP.2.symm
  have hSL : diagonal ℓ ∈ G ∨ -diagonal ℓ ∈ G := by
    rcases sl_mk_eq_sign (diagonal ℓ) (M a) hSame with he | he
    · exact Or.inl (he.symm ▸ hMem a)
    · have he' : -diagonal ℓ = M a := by rw [he,neg_neg]
      exact Or.inr (he'.symm ▸ hMem a)
  have hOff (c : Deck R.val) (hc : ¬ Commute a c) : M c 1 0 ≠ 0 := by
    intro h10
    have h01 := (offDiagonal_zero_iff_of_signed_diagonal_mem G ℓ hP.1.ne' hSL (M c)
      (Or.inl (hMem c))).mpr h10
    have hDiagZeros : diagonal ℓ 0 1 = 0 ∧ diagonal ℓ 1 0 = 0 := by simp [diagonal_val]
    have hMat := commute_diagonal_matrices (diagonal ℓ) (M c) hDiagZeros ⟨h01,h10⟩
    have hPSL := hMat.map (projectInFrame P)
    rw [hDiag,hProj,← hP.2] at hPSL
    exact hc (rho.property.faithful (by simpa only [map_mul] using hPSL.eq))
  have hUpper (c : Deck R.val) (hc : ¬ Commute a c) : M c 0 1 ≠ 0 := fun h0 =>
    hOff c hc ((offDiagonal_zero_iff_of_signed_diagonal_mem G ℓ hP.1.ne' hSL (M c)
      (Or.inl (hMem c))).mp h0)
  let W (t : ℝ) := M y * diagonal t * M z * (diagonal t)⁻¹
  have hWord (t) : projectInFrame P (W t) = (tau t).hom b := by
    obtain ⟨F,hSides⟩ := hTw t
    have hT := actual_twist_translation_eq_of_normalizations F P ℓ hP.1
      (hSides.1.2.symm.trans hP.2) t
    have hY := hSides.2.1 (⟨y,hy⟩ : componentStabilizer A E.left)
    have hZ := hSides.2.2 (⟨z,hz⟩ : componentStabilizer A E.right)
    change (tau t).hom y = _ at hY
    change (tau t).hom z = _ at hZ
    rw [← hyz,map_mul (tau t).hom y z,hY,hZ,hT]
    simp only [W,map_mul,map_inv,hProj,hDiag]; group
  have hHyp (t) : 2 < |Matrix.trace (W t).val| := by
    have hAx := hAxial t
    rw [← hWord] at hAx
    change IsAxial (project (P * W t * P⁻¹)) at hAx
    have hTrace := (isAxial_mk_iff (P * W t * P⁻¹)).mp hAx
    rwa [trace_conjugate] at hTrace
  refine ⟨M y,M z,mul_ne_zero (hOff y hY) (hUpper z hZ),
    mul_ne_zero (hUpper y hY) (hOff z hZ),hHyp,?_⟩
  intro t
  rw [← hWord]
  change translationLength (P * W t * P⁻¹) = translationLength (W t)
  exact translationLength_conjugate _ _

/-- The physical two-crossing fibre is regular for the literal
side-group relation and any axial readout of the actual opposite word. -/
theorem separating_twist_crossed_length_fibre_regular
    {R : CofiniteSurfaceGroup} {n : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : PSLAxis R.val) (E : CutSides A)
    (rho : BorderedWP.MarkedRepresentation P₀ L) (tau : ℝ → Representation R)
    (P : SL(2,ℝ)) (hP : NormalizesImageAxis rho.val A.deck P)
    (hTw : ∀ t, ∃ F, SeparatingTwistRelation E rho.val (tau t) F t)
    (b y z : Deck R.val) (hyz : y*z = b)
    (hy : y ∈ componentStabilizer A E.left)
    (hz : z ∈ componentStabilizer A E.right)
    (hY : ¬ Commute A.deck y) (hZ : ¬ Commute A.deck z)
    (hAxial : ∀ t, IsAxial ((tau t).hom b)) :
    ∃ d : ℝ → ℝ,
      (∀ t, HasDerivAt (fun u : ℝ => physicalLength ((tau u).hom b)) (d t) t) ∧
      Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton := by
  obtain ⟨U,V,hUV,_,hHyp,hLen⟩ := separating_twist_crossed_length_fibre_matrices
    A E rho tau P hP hTw b y z hyz hy hz hY hZ hAxial
  obtain ⟨d,hD,hCont,hCrit⟩ := twice_crossing_length_fibre_regular U V hHyp (Or.inl hUV)
  refine ⟨d,fun t => ?_,hCont,hCrit⟩
  simpa only [hLen] using hD t

/-- The actual opposite-cuff length has a two-exponential trace profile
with both coefficients nonzero and absolute trace uniformly above two. -/
theorem separating_twist_crossed_length_exponential_profile
    {R : CofiniteSurfaceGroup} {n : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : PSLAxis R.val) (E : CutSides A)
    (rho : BorderedWP.MarkedRepresentation P₀ L) (tau : ℝ → Representation R)
    (P : SL(2,ℝ)) (hP : NormalizesImageAxis rho.val A.deck P)
    (hTw : ∀ t, ∃ F, SeparatingTwistRelation E rho.val (tau t) F t)
    (b y z : Deck R.val) (hyz : y*z = b)
    (hy : y ∈ componentStabilizer A E.left)
    (hz : z ∈ componentStabilizer A E.right)
    (hY : ¬ Commute A.deck y) (hZ : ¬ Commute A.deck z)
    (hAxial : ∀ t, IsAxial ((tau t).hom b)) :
    ∃ a b' c : ℝ, a ≠ 0 ∧ b' ≠ 0 ∧
      (∀ t : ℝ, 2 < |a * Real.exp t + b' * Real.exp (-t) + c|) ∧
      ∀ t : ℝ, physicalLength ((tau t).hom b) =
        2 * Real.arcosh (|a * Real.exp t + b' * Real.exp (-t) + c| / 2) := by
  obtain ⟨U,V,hA,hB,hHyp,hLen⟩ := separating_twist_crossed_length_fibre_matrices
    A E rho tau P hP hTw b y z hyz hy hz hY hZ hAxial
  let a := U 1 0 * V 0 1
  let b' := U 0 1 * V 1 0
  let c := U 0 0 * V 0 0 + U 1 1 * V 1 1
  have he (t : ℝ) : Matrix.trace (U * diagonal t * V * (diagonal t)⁻¹).val =
      a * Real.exp t + b' * Real.exp (-t) + c := by
    calc
      _ = c + Real.exp (-t) * b' + Real.exp t * a := trace_twiceCrossingHolonomy U V t
      _ = _ := by ring
  refine ⟨a,b',c,hA,hB,fun t => (he t) ▸ hHyp t,?_⟩
  intro t
  rw [hLen t,translationLength_eq_arcosh _ (hHyp t),he]

/-- When the opposite cuff has its reduced two-side word, the actual
bordered Fenchel–Nielsen twist gives a continuously differentiable length
fibre with at most one critical point. -/
theorem actual_bordered_twice_crossing_length_fibre_regular
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P₀ g) (i : Fin (WP.V5.Local.Statements.pantsDimension g n))
    (rho : BorderedWP.MarkedRepresentation P₀ L) (tau : ℝ → BorderedWP.MarkedRepresentation P₀ L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : SL(2,ℝ)) (hP : NormalizesImageAxis rho.val (D.axis i).deck P)
    (hTw : ∀ t, BorderedWP.PhysicalTwistRelation D i rho (tau t) t)
    (b : PSLAxis R.val) (y z : Deck R.val) (hyz : y*z = b.deck)
    (hy : y ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hz : z ∈ componentStabilizer (D.axis i) (D.sides i).right)
    (hY : ¬ Commute (D.axis i).deck y) (hZ : ¬ Commute (D.axis i).deck z) :
    ∃ d : ℝ → ℝ,
      (∀ t, HasDerivAt (fun u : ℝ => physicalLength ((tau u).val.hom b.deck)) (d t) t) ∧
      Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton := by
  refine separating_twist_crossed_length_fibre_regular (D.axis i) (D.sides i) rho
    (fun t => (tau t).val) P hP ?_ b.deck y z hyz hy hz hY hZ ?_
  · intro t
    obtain ⟨F,h | h⟩ := hTw t
    · exact ⟨F,h.2⟩
    · obtain ⟨S,_,h⟩ := h
      exact ⟨F,cut_side_readout_of_nonseparatingTwistRelation S rho.val (tau t).val F t h⟩
  · intro t
    exact marked_reference_axis_is_axial (tau t) l b

/-- The same actual marked twice-crossing cuff has a full exponential
length profile under the original physical twist on its own face. -/
theorem actual_bordered_twice_crossing_length_exponential_profile
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P₀ g) (i : Fin (WP.V5.Local.Statements.pantsDimension g n))
    (rho : BorderedWP.MarkedRepresentation P₀ L) (tau : ℝ → BorderedWP.MarkedRepresentation P₀ L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : SL(2,ℝ)) (hP : NormalizesImageAxis rho.val (D.axis i).deck P)
    (hTw : ∀ t, BorderedWP.PhysicalTwistRelation D i rho (tau t) t)
    (b : PSLAxis R.val) (y z : Deck R.val) (hyz : y*z = b.deck)
    (hy : y ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hz : z ∈ componentStabilizer (D.axis i) (D.sides i).right)
    (hY : ¬ Commute (D.axis i).deck y) (hZ : ¬ Commute (D.axis i).deck z) :
    ∃ a b' c : ℝ, a ≠ 0 ∧ b' ≠ 0 ∧
      (∀ t : ℝ, 2 < |a * Real.exp t + b' * Real.exp (-t) + c|) ∧
      ∀ t : ℝ, physicalLength ((tau t).val.hom b.deck) =
        2 * Real.arcosh (|a * Real.exp t + b' * Real.exp (-t) + c| / 2) := by
  refine separating_twist_crossed_length_exponential_profile (D.axis i) (D.sides i) rho
    (fun t => (tau t).val) P hP ?_ b.deck y z hyz hy hz hY hZ ?_
  · intro t
    obtain ⟨F,h | h⟩ := hTw t
    · exact ⟨F,h.2⟩
    · obtain ⟨S,_,h⟩ := h
      exact ⟨F,cut_side_readout_of_nonseparatingTwistRelation S rho.val (tau t).val F t h⟩
  · intro t
    exact marked_reference_axis_is_axial (tau t) l b

#print axioms separating_twist_crossed_length_fibre_regular
#print axioms actual_bordered_twice_crossing_length_fibre_regular

end WP.V5.BoundaryRelabelProposal
