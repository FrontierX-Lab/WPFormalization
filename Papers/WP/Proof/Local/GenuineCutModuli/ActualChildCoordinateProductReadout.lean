import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredCutProductChart

/-! Combine the retained physical coordinates with the actual complete
child coordinate readouts using exactly their original ordered cuff slots. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory

namespace WP.V5.GenuineChildCut

open WP.External WP.V5.Local.FN WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

variable {g n r : ℕ} (D : MulticurveCutData n r)
  (slot : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D)

local notation "X" => PositiveFNDomain g n
local notation "Y" => PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)
local notation "b" c:max i:max => slot.symm (Sum.inr ⟨c,i⟩)
local notation "a" i:max => slot.symm (Sum.inl i)

/-- The physical chart keeps its own retained variables and uses the
child chart only for the ordered internal variables. -/
def actualChildCoordinateProductReadout (x : X → PositiveLengths r)
    (z : X → CutFNPositiveChildren D) (p : X) : Y :=
  (x p, (fun i => p.val.2 (a i),z p))

/-- Componentwise length and physical twist laws give the full measured
equivalence to the independent length, twist and original child factors. -/
theorem exists_actual_child_coordinate_product_readout
    (x : X → PositiveLengths r) (z : X → CutFNPositiveChildren D)
    (hx : Measurable x) (hz : Measurable z)
    (hX : ∀ p i, (x p).val i = p.val.1 (a i))
    (hLen : ∀ p c i, (z p c).val.1 i = p.val.1 (b c i))
    (ε : CutFNChildSlot D → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hKeep : ∀ p i t, z (borderedFNTwistCoordinate (a i) p t) = z p)
    (hOwn : ∀ p c i t, z (borderedFNTwistCoordinate (b c i) p t) c =
      borderedFNTwistCoordinate i (z p c) (ε ⟨c,i⟩*t))
    (hOther : ∀ p c i t d, d ≠ c → z (borderedFNTwistCoordinate (b c i) p t) d = z p d) :
    ∃ C : X ≃ᵐ Y, (C : X → Y) = actualChildCoordinateProductReadout D slot x z ∧
      MeasurePreserving C (positiveCoordinateMeasure g n) (positiveLengthMeasure.prod
        (volume.prod (Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)))) := by
  classical
  let f := actualChildCoordinateProductReadout D slot x z
  let sgn (i : Fin (pantsDimension g n)) := Sum.elim (fun _ => (1 : ℝ)) ε (slot i)
  let e := cutFNPositiveCoordinates D slot
  let q := e.symm ∘ f
  have hf : Measurable f := hx.prodMk ((measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (a i)).comp (measurable_snd.comp measurable_subtype_coe)).prodMk hz)
  have hSgn (i : Fin (pantsDimension g n)) : sgn i = 1 ∨ sgn i = -1 := by
    rcases hi : slot i with j | j
    · exact Or.inl (show sgn i = 1 by simp [sgn,hi])
    · simpa only [sgn,hi,Sum.elim_inr] using hε j
  have hLength (p : X) : (q p).val.1 = p.val.1 := by
    funext i
    obtain ⟨j,rfl⟩ := slot.symm.surjective i
    change Sum.elim (x p).val (fun j => (z p j.1).val.1 j.2) (slot (slot.symm j)) = _
    rw [Equiv.apply_symm_apply]
    rcases j with j | ⟨c,j⟩
    · exact hX p j
    · exact hLen p c j
  have hTwist (p : X) (i : Fin (pantsDimension g n)) (t : ℝ) :
      q (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (q p) (sgn i*t) := by
    apply Subtype.ext
    apply Prod.ext
    · rw [hLength]
      exact (hLength p).symm
    funext j
    obtain ⟨i,rfl⟩ := slot.symm.surjective i
    obtain ⟨j,rfl⟩ := slot.symm.surjective j
    let p' := borderedFNTwistCoordinate (slot.symm i) p t
    change Sum.elim (fun d => p'.val.2 (a d)) (fun d => (z p' d.1).val.2 d.2) (slot (slot.symm j)) =
      Sum.elim (fun d => p.val.2 (a d)) (fun d => (z p d.1).val.2 d.2) (slot (slot.symm j)) +
      (if slot.symm j = slot.symm i then (Sum.elim (fun _ => (1 : ℝ)) ε (slot (slot.symm i)))*t else 0)
    simp only [Equiv.apply_symm_apply,slot.symm.injective.eq_iff]
    rcases i with i | ⟨c,i⟩ <;> rcases j with j | ⟨d,j⟩
    · simp only [Sum.elim_inl,Sum.inl.injEq,one_mul,p',borderedFNTwistCoordinate,slot.symm.injective.eq_iff]
    · simp only [Sum.elim_inl,Sum.elim_inr,reduceCtorEq,ite_false,add_zero]
      rw [show z p' = z p from hKeep p i t]
    · simp only [Sum.elim_inl,Sum.elim_inr,reduceCtorEq,ite_false,add_zero,p',borderedFNTwistCoordinate,
        slot.symm.injective.eq_iff]
    · simp only [Sum.elim_inr,Sum.inr.injEq]
      by_cases h : d = c
      · subst d
        rw [show z p' c = borderedFNTwistCoordinate i (z p c) (ε ⟨c,i⟩*t) from hOwn p c i t]
        simp only [borderedFNTwistCoordinate,Sigma.mk.inj_iff,heq_eq_eq,true_and]
      · rw [show z p' d = z p d from hOther p c i t d h]
        simp only [Sigma.mk.inj_iff,h,false_and,ite_false,add_zero]
  exact exists_measurePreserving_cut_product_chart D (positiveCoordinateMeasure g n) (MeasurableEquiv.refl X)
    (MeasurePreserving.id _) slot f hf sgn hSgn hLength hTwist

end WP.V5.GenuineChildCut
