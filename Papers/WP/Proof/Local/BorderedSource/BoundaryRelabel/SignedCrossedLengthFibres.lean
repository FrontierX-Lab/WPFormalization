import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeCrossedLengthReciprocity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SingleCuffReciprocalMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedFourHoledLengthFibre

/-! Both actual crossed-length fibres are regular for the signed
two-sided period words of the old and the replacement cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier
open WP.V5.Local.CuspLabels (isAxial_conjugate isAxial_inv)
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)
open WP.V5.Local.BorderedSource (marked_reference_axis_is_axial)

private theorem physical_axial_signed_word {R : CofiniteSurfaceGroup} (rho : Representation R)
    (a d : Deck R.val) (h : d = a ∨ d = a⁻¹) (ha : IsAxial (rho.hom a)) :
    IsAxial (rho.hom d) ∧ physicalLength (rho.hom d) = physicalLength (rho.hom a) := by
  rcases h with rfl | rfl
  · exact ⟨ha,rfl⟩
  · rw [map_inv,physicalLength_inv]
    exact ⟨isAxial_inv ha,rfl⟩

/-- The two incident actual chamber words can read the opposite primitive
in either orientation and either order of the local side labels. -/
theorem signed_separating_twist_crossed_length_fibre_regular
    {R : CofiniteSurfaceGroup} {n : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : PSLAxis R.val) (E : CutSides A)
    (rho : BorderedWP.MarkedRepresentation P₀ L) (tau : ℝ → Representation R)
    (hTw : ∀ t, ∃ F, SeparatingTwistRelation E rho.val (tau t) F t)
    (b y z : Deck R.val) (hyz : y*z = b ∨ y*z = b⁻¹)
    (hSide : (y ∈ componentStabilizer A E.left ∧ z ∈ componentStabilizer A E.right) ∨
      (y ∈ componentStabilizer A E.right ∧ z ∈ componentStabilizer A E.left))
    (hY : ¬ Commute A.deck y) (hZ : ¬ Commute A.deck z)
    (hAxial : ∀ t, IsAxial ((tau t).hom b)) :
    ∃ d : ℝ → ℝ,
      (∀ t, HasDerivAt (fun u : ℝ => physicalLength ((tau u).hom b)) (d t) t) ∧
      Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton := by
  obtain ⟨P,hP⟩ := hTw 0
  have hRead (t : ℝ) := physical_axial_signed_word (tau t) b (y*z) hyz (hAxial t)
  have hReg (u v : Deck R.val) (hu : u ∈ componentStabilizer A E.left)
      (hv : v ∈ componentStabilizer A E.right)
      (hU : ¬ Commute A.deck u) (hV : ¬ Commute A.deck v)
      (h : ∀ t, IsAxial ((tau t).hom (u*v)) ∧
        physicalLength ((tau t).hom (u*v)) = physicalLength ((tau t).hom b)) :
      ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun u : ℝ => physicalLength ((tau u).hom b)) (d t) t) ∧
        Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton := by
    obtain ⟨d,hd,hCont,hCrit⟩ := separating_twist_crossed_length_fibre_regular A E rho tau P
      hP.1 hTw (u*v) u v rfl hu hv hU hV (fun t => (h t).1)
    have hEq : (fun t : ℝ => physicalLength ((tau t).hom (u*v))) =
        (fun t : ℝ => physicalLength ((tau t).hom b)) := funext fun t => (h t).2
    rw [hEq] at hd
    exact ⟨d,hd,hCont,hCrit⟩
  rcases hSide with h | h
  · exact hReg y z h.1 h.2 hY hZ hRead
  · apply hReg z y h.2 h.1 hZ hY
    intro t
    rw [show z*y = z*(y*z)*z⁻¹ by group,map_mul,map_mul,map_inv,physicalLength_conjugate]
    exact ⟨isAxial_conjugate (hRead t).1 _,(hRead t).2⟩

private theorem side_group_values_of_chart_twist
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {D : ReferencePants R P g} {i : Fin (pantsDimension g n)}
    {rho tau : BorderedWP.MarkedRepresentation P L} {t : ℝ}
    (h : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    ∃ F, SeparatingTwistRelation (D.sides i) rho.val tau.val F t := by
  obtain ⟨F,hF | ⟨S,_,hF⟩⟩ := h
  · exact ⟨F,hF.2⟩
  · exact ⟨F,cut_side_readout_of_nonseparatingTwistRelation S rho.val tau.val F t hF⟩

/-- The original ambient one-cuff change preserves the marked WP measure
once its shared physical periods and the exact common cuff coordinates
are read. The entire family of common twists remains as a full factor. -/
theorem original_bordered_ambient_changed_cuff_measure_of_shared_period_words
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D E : ReferencePants R P g)
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i : Fin (pantsDimension g n))
    (hCommonLength : let H := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
      ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}), (H p).val.1 j.val = p.val.1 j.val)
    (hCommonTwists : let H := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
      ∀ (p : PositiveFNDomain g n) (j : {j // j ≠ i}) (t : ℝ),
        H (borderedFNTwistCoordinate j.val p t) = borderedFNTwistCoordinate j.val (H p) t)
    (b : PSLAxis R.val) (V : CutSides b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hAxis : r.deck (E.axis i).deck = b.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      r.deck.symm v ∈ componentStabilizer (E.axis i)
        (if flip then (E.sides i).right else (E.sides i).left))
    (hRight : ∀ v ∈ componentStabilizer b V.right,
      r.deck.symm v ∈ componentStabilizer (E.axis i)
        (if flip then (E.sides i).left else (E.sides i).right))
    (x y z : Deck R.val)
    (hxy : x*y = (D.axis i).deck ∨ x*y = (D.axis i).deck⁻¹)
    (hyz : y*z = b.deck ∨ y*z = b.deck⁻¹)
    (hSidesA : (y ∈ componentStabilizer (D.axis i) (D.sides i).left ∧
      z ∈ componentStabilizer (D.axis i) (D.sides i).right) ∨
      (y ∈ componentStabilizer (D.axis i) (D.sides i).right ∧
        z ∈ componentStabilizer (D.axis i) (D.sides i).left))
    (hSidesB : (y ∈ componentStabilizer b V.left ∧ x ∈ componentStabilizer b V.right) ∨
      (y ∈ componentStabilizer b V.right ∧ x ∈ componentStabilizer b V.left))
    (hAy : ¬ Commute (D.axis i).deck y) (hAz : ¬ Commute (D.axis i).deck z)
    (hBx : ¬ Commute b.deck x) (hBy : ¬ Commute b.deck y) :
    MeasurePreserving (r.markedHomeomorph P L)
      (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  classical
  let T := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
  have hBase (p : PositiveFNDomain g n) : ∃ rho : BorderedWP.MarkedRepresentation P L,
      C₀.chart (BorderedWP.toMarkedClass rho) = p := by
    obtain ⟨rho,hrho⟩ := Quot.exists_rep (C₀.chart.symm p)
    refine ⟨rho,?_⟩
    change BorderedWP.toMarkedClass rho = _ at hrho
    rw [hrho,C₀.chart.apply_symm_apply]
  have hImage (rho : BorderedWP.MarkedRepresentation P L) :
      T (C₀.chart (BorderedWP.toMarkedClass rho)) =
        C₁.chart (BorderedWP.toMarkedClass (r.move P L rho)) := by
    change C₁.chart (r.markedHomeomorph P L (C₀.chart.symm
      (C₀.chart (BorderedWP.toMarkedClass rho)))) = _
    rw [C₀.chart.symm_apply_apply]
    rfl
  refine original_ambient_changed_cuff_marked_measure_of_physical_reciprocity C₀ C₁ _ i
    hCommonLength hCommonTwists ?_ ?_ ?_
  · dsimp only
    intro p
    obtain ⟨rho,rfl⟩ := hBase p
    choose tau hTau _ using (fun t : ℝ => C₀.physicalTwists rho i t)
    obtain ⟨d,hd,hD,hCrit⟩ := signed_separating_twist_crossed_length_fibre_regular (D.axis i) (D.sides i)
      rho (fun t => (tau t).val) (fun t => side_group_values_of_chart_twist (hTau t))
      b.deck y z hyz hSidesA hAy hAz (fun t => marked_reference_axis_is_axial (tau t) l b)
    have h : (fun t : ℝ => (T (borderedFNTwistCoordinate i
        (C₀.chart (BorderedWP.toMarkedClass rho)) t)).val.1 i) =
        (fun t : ℝ => physicalLength ((tau t).val.hom b.deck)) := by
      funext t
      rw [← show C₀.chart (BorderedWP.toMarkedClass (tau t)) =
        borderedFNTwistCoordinate i (C₀.chart (BorderedWP.toMarkedClass rho)) t from
          Subtype.ext (C₀.actualTwist _ _ _ _ (hTau t)),hImage,C₁.actualLength]
      change physicalLength ((tau t).val.hom (r.deck (E.axis i).deck)) = _
      rw [hAxis]
      rcases hs with he | he
      · rw [he,zpow_one]
      · rw [he,zpow_neg_one,map_inv,physicalLength_inv]
    change ∃ d, (∀ t, HasDerivAt (fun u : ℝ => (T (borderedFNTwistCoordinate i
      (C₀.chart (BorderedWP.toMarkedClass rho)) u)).val.1 i) (d t) t) ∧
      Continuous d ∧ {t | d t = 0}.Subsingleton
    rw [h]
    exact ⟨d,hd,hD,hCrit⟩
  · dsimp only
    intro q
    obtain ⟨p,rfl⟩ := T.surjective q
    obtain ⟨rho,rfl⟩ := hBase p
    let p₀ := C₀.chart (BorderedWP.toMarkedClass rho)
    let q₀ := C₁.chart (BorderedWP.toMarkedClass (r.move P L rho))
    let sign : ℝ := if flip then -(s : ℝ) else (s : ℝ)
    have hSign : sign = 1 ∨ sign = -1 := by
      rcases hs with he | he <;> cases h : flip <;> simp [sign,he,h]
    have hSignNe : sign ≠ 0 := by rcases hSign with h | h <;> rw [h] <;> norm_num
    have hTime (t : ℝ) : sign*(sign*t) = t := by
      rcases hSign with h | h <;> rw [h] <;> ring
    choose tau hTau _ using (fun t : ℝ => C₁.physicalTwists (r.move P L rho) i t)
    have hPull (t : ℝ) := original_bordered_pullback_relative_separating_twist_conjugate
      r E i b V s hs hAxis flip hLeft hRight rho (tau (sign*t)) (sign*t) (hTau (sign*t))
    choose K w hK hConj using hPull
    have hPhysical (t : ℝ) : ∃ F, SeparatingTwistRelation V rho.val (w t) F t := by
      refine ⟨K t,?_⟩
      have h := hK t
      have he : (if flip then -((s : ℝ)*(sign*t)) else (s : ℝ)*(sign*t)) = sign*(sign*t) := by
        simp only [sign,ite_mul,neg_mul]
      rwa [he,hTime] at h
    have hReadout (t : ℝ) :
        IsAxial ((w t).hom (D.axis i).deck) ∧
        physicalLength ((w t).hom (D.axis i).deck) =
          physicalLength ((r.backMove P L (tau (sign*t))).val.hom (D.axis i).deck) := by
      obtain ⟨c,hc⟩ := hConj t
      rw [hc]
      constructor
      · have hAx := marked_reference_axis_is_axial (r.backMove P L (tau (sign*t))) l (D.axis i)
        change IsAxial ((r.backMove P L (tau (sign*t))).val.hom (D.axis i).deck) at hAx
        simpa only [inv_inv] using isAxial_conjugate hAx c⁻¹
      · simpa only [inv_inv] using physicalLength_conjugate
          ((r.backMove P L (tau (sign*t))).val.hom (D.axis i).deck) c⁻¹
    have hSides : (x ∈ componentStabilizer b V.left ∧ y ∈ componentStabilizer b V.right) ∨
        (x ∈ componentStabilizer b V.right ∧ y ∈ componentStabilizer b V.left) := by
      rcases hSidesB with h | h
      · exact Or.inr ⟨h.2,h.1⟩
      · exact Or.inl ⟨h.2,h.1⟩
    obtain ⟨d,hd,hD,hCrit⟩ := signed_separating_twist_crossed_length_fibre_regular b V rho w
      hPhysical (D.axis i).deck x y hxy hSides hBx hBy (fun t => (hReadout t).1)
    have hEq (t : ℝ) : (T.symm (borderedFNTwistCoordinate i q₀ (sign*t))).val.1 i =
        physicalLength ((w t).hom (D.axis i).deck) := by
      rw [← show C₁.chart (BorderedWP.toMarkedClass (tau (sign*t))) =
        borderedFNTwistCoordinate i q₀ (sign*t) from
          Subtype.ext (C₁.actualTwist _ _ _ _ (hTau (sign*t))), (hReadout t).2]
      change (C₀.chart ((r.markedHomeomorph P L).symm (C₁.chart.symm
        (C₁.chart (BorderedWP.toMarkedClass (tau (sign*t))))))).val.1 i = _
      rw [C₁.chart.symm_apply_apply]
      exact C₀.actualLength (r.backMove P L (tau (sign*t))) i
    have hF : (fun t : ℝ => (T.symm (borderedFNTwistCoordinate i (T p₀) t)).val.1 i) =
        (fun t : ℝ => physicalLength ((w (sign*t)).hom (D.axis i).deck)) := by
      funext t
      have he := hEq (sign*t)
      rw [hTime] at he
      exact (congrArg (fun q => (T.symm (borderedFNTwistCoordinate i q t)).val.1 i)
        (hImage rho)).trans he
    let d' (t : ℝ) := d (sign*t)*sign
    change ∃ d, (∀ t, HasDerivAt (fun u : ℝ => (T.symm
      (borderedFNTwistCoordinate i (T p₀) u)).val.1 i) (d t) t) ∧
      Continuous d ∧ {t | d t = 0}.Subsingleton
    rw [hF]
    refine ⟨d',fun t => ?_,(hD.comp (continuous_const.mul continuous_id)).mul continuous_const,?_⟩
    · have hS : HasDerivAt (fun u : ℝ => sign*u) sign t := by
        have hh : HasDerivAt (fun u : ℝ => sign*u) (sign*1) t :=
          (show HasDerivAt (fun u : ℝ => u) 1 t from hasDerivAt_id t).const_mul sign
        rwa [mul_one] at hh
      exact (hd (sign*t)).comp t hS
    · intro u hu v hv
      apply mul_left_cancel₀ hSignNe
      exact hCrit ((mul_eq_zero.mp hu).resolve_right hSignNe)
        ((mul_eq_zero.mp hv).resolve_right hSignNe)
  · dsimp only
    intro p
    obtain ⟨rho,rfl⟩ := hBase p
    exact original_bordered_relative_crossed_length_absolute_reciprocity D E C₀ C₁ r i i
      rho b V s hs hAxis flip hLeft hRight x y z hxy hyz hSidesA hSidesB

/-- The actual changed sole waist preserves the original marked WP
measure once its shared native period words and the same based oriented
relative marking are read. Both full real twist fibres follow from those
words, including their critical-point and reciprocal derivative bounds. -/
theorem original_bordered_changed_single_cuff_measure_of_shared_period_words
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D E : ReferencePants R P g)
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i : Fin (pantsDimension g n))
    (hOne : Subsingleton (Fin (pantsDimension g n)))
    (b : PSLAxis R.val) (V : CutSides b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hAxis : r.deck (E.axis i).deck = b.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      r.deck.symm v ∈ componentStabilizer (E.axis i)
        (if flip then (E.sides i).right else (E.sides i).left))
    (hRight : ∀ v ∈ componentStabilizer b V.right,
      r.deck.symm v ∈ componentStabilizer (E.axis i)
        (if flip then (E.sides i).left else (E.sides i).right))
    (x y z : Deck R.val)
    (hxy : x*y = (D.axis i).deck ∨ x*y = (D.axis i).deck⁻¹)
    (hyz : y*z = b.deck ∨ y*z = b.deck⁻¹)
    (hSidesA : (y ∈ componentStabilizer (D.axis i) (D.sides i).left ∧
      z ∈ componentStabilizer (D.axis i) (D.sides i).right) ∨
      (y ∈ componentStabilizer (D.axis i) (D.sides i).right ∧
        z ∈ componentStabilizer (D.axis i) (D.sides i).left))
    (hSidesB : (y ∈ componentStabilizer b V.left ∧ x ∈ componentStabilizer b V.right) ∨
      (y ∈ componentStabilizer b V.right ∧ x ∈ componentStabilizer b V.left))
    (hAy : ¬ Commute (D.axis i).deck y) (hAz : ¬ Commute (D.axis i).deck z)
    (hBx : ¬ Commute b.deck x) (hBy : ¬ Commute b.deck y) :
    MeasurePreserving (r.markedHomeomorph P L)
      (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  refine original_bordered_ambient_changed_cuff_measure_of_shared_period_words l D E C₀ C₁ r i
    ?_ ?_ b V s hs hAxis flip hLeft hRight x y z hxy hyz hSidesA hSidesB hAy hAz hBx hBy
  · dsimp only
    intro _ j
    exact (j.property (hOne.elim j.val i)).elim
  · dsimp only
    intro _ j _
    exact (j.property (hOne.elim j.val i)).elim

#print axioms signed_separating_twist_crossed_length_fibre_regular
#print axioms original_bordered_ambient_changed_cuff_measure_of_shared_period_words
#print axioms original_bordered_changed_single_cuff_measure_of_shared_period_words

end WP.V5.BoundaryRelabelProposal
