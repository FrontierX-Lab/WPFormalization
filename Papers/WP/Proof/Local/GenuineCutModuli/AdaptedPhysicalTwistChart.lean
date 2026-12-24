import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SignedCommonCuffMeasure

/-! A Borel readout retaining the positive lengths and every actual real
cuff translation is a measured coordinate equivalence, even when its
origins vary measurably with all the lengths. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Function MeasureTheory
open scoped BigOperators

namespace WP.V5.GenuineChildCut

open WP.V5.Local.FN WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

variable {g n : ℕ}
local notation "X" => PositiveFNDomain g n
local notation "E" => Fin (pantsDimension g n) → ℝ

def borderedFNPhysicalTwistVector (p : X) (t : E) : X :=
  ⟨(p.val.1,p.val.2+t),p.property⟩

/-- Real covariance for every original cuff gives covariance along the
whole simultaneous physical twist vector. -/
theorem original_positive_coordinate_twist_vector_covariance (f : X → X)
    (hTwist : ∀ p i t, f (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (f p) t)
    (p : X) (t : E) : f (borderedFNPhysicalTwistVector p t) = borderedFNPhysicalTwistVector (f p) t := by
  classical
  have hSingle (p : X) (i : Fin (pantsDimension g n)) (s : ℝ) :
      borderedFNPhysicalTwistVector p (Pi.single i s) = borderedFNTwistCoordinate i p s := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext j
      simp [borderedFNPhysicalTwistVector,borderedFNTwistCoordinate,Pi.single_apply]
  have hAdd (p : X) (s t : E) : borderedFNPhysicalTwistVector (borderedFNPhysicalTwistVector p s) t = borderedFNPhysicalTwistVector p (s+t) := by
    apply Subtype.ext
    exact Prod.ext rfl (add_assoc _ _ _)
  let u (I : Finset (Fin (pantsDimension g n))) : E := ∑ i ∈ I, Pi.single i (t i)
  have hSet (I : Finset (Fin (pantsDimension g n))) : f (borderedFNPhysicalTwistVector p (u I)) = borderedFNPhysicalTwistVector (f p) (u I) := by
    induction I using Finset.induction_on with
    | empty => simp [u,borderedFNPhysicalTwistVector]
    | @insert i I hi hI =>
      have hU : u (insert i I) = u I + Pi.single i (t i) := by simp [u,Finset.sum_insert hi,add_comm]
      rw [hU,← hAdd,← hAdd,hSingle,hTwist,hI,hSingle]
  have hT : u Finset.univ = t := by
    funext i
    simp [u,Finset.sum_apply,Pi.single_apply]
  rw [←hT]
  exact hSet Finset.univ

/-- The affine physical twist readout has a Borel inverse and preserves
exactly the original positive marked coordinate measure. -/
theorem exists_measured_adapted_physical_twist_chart (f : X → X) (hf : Measurable f)
    (hLength : ∀ p, (f p).val.1 = p.val.1)
    (hTwist : ∀ p i t, f (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (f p) t) :
    ∃ e : X ≃ᵐ X, (e : X → X) = f ∧
      MeasurePreserving e (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  let zeroTwist (p : X) : X := ⟨(p.val.1,0),p.property⟩
  let origin (p : X) : E := (f (zeroTwist p)).val.2
  have hAff (p : X) : (f p).val.2 = origin p+p.val.2 := by
    have h := original_positive_coordinate_twist_vector_covariance f hTwist (zeroTwist p) p.val.2
    change f ⟨(p.val.1,0+p.val.2),p.property⟩ = _ at h
    have hP : (⟨(p.val.1,0+p.val.2),p.property⟩ : X) = p := by
      apply Subtype.ext
      exact Prod.ext rfl (zero_add _)
    rw [hP] at h
    exact congrArg (fun a : X => a.val.2) h
  have hOrigin (p q : X) (h : p.val.1 = q.val.1) : origin p = origin q := by
    apply congrArg (fun a : X => (f a).val.2)
    exact Subtype.ext (Prod.ext h rfl)
  let inv (p : X) : X := ⟨(p.val.1,p.val.2-origin p),p.property⟩
  let e : X ≃ᵐ X :=
    { toFun := f
      invFun := inv
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · exact hLength p
        · change (f p).val.2 - origin (f p) = p.val.2
          rw [hAff,hOrigin (f p) p (hLength p)]
          abel
      right_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · exact hLength (inv p)
        · rw [hAff,hOrigin (inv p) p rfl]
          change origin p+(p.val.2-origin p) = p.val.2
          abel
      measurable_toFun := hf
      measurable_invFun := by
        have hz : Measurable zeroTwist := ((measurable_fst.comp measurable_subtype_coe).prodMk
          measurable_const).subtype_mk
        have ho : Measurable origin := (measurable_snd.comp measurable_subtype_coe).comp (hf.comp hz)
        exact ((measurable_fst.comp measurable_subtype_coe).prodMk
          ((measurable_snd.comp measurable_subtype_coe).sub ho)).subtype_mk }
  exact ⟨e,rfl,positiveCoordinateMeasure_preserved_of_measurable_cuff_twists e hLength hTwist⟩

/-- Reversing an independently named child cuff does not alter the marked
positive coordinate measure. The actual physical signs may vary by cuff. -/
theorem exists_measured_adapted_signed_physical_twist_chart (f : X → X) (hf : Measurable f)
    (sign : E) (hSign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hLength : ∀ p, (f p).val.1 = p.val.1)
    (hTwist : ∀ p i t, f (borderedFNTwistCoordinate i p t) =
      borderedFNTwistCoordinate i (f p) (sign i*t)) :
    ∃ e : X ≃ᵐ X, (e : X → X) = f ∧
      MeasurePreserving e (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  classical
  let a := signedPositiveFNCoordinates (Equiv.refl _) sign
  let k := a.symm ∘ f
  have hA (p : X) : a (k p) = f p := a.apply_symm_apply (f p)
  have hLenA (p : X) : (a p).val.1 = p.val.1 := by
    have h := signedPositiveFNCoordinates_apply (Equiv.refl _) sign hSign p
    exact (congrArg (fun z : FNCoordinateSpace g n => z.1) h).trans rfl
  have hkLen (p : X) : (k p).val.1 = p.val.1 := by
    rw [←hLenA (k p),hA,hLength]
  have hA_twist (p : X) (i : Fin (pantsDimension g n)) (t : ℝ) :
      a (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (a p) (sign i*t) := by
    apply Subtype.ext
    change (signedPositiveFNCoordinates (Equiv.refl _) sign (borderedFNTwistCoordinate i p t)).val = _
    rw [signedPositiveFNCoordinates_apply _ _ hSign]
    apply Prod.ext
    · exact (hLenA p).symm
    · funext j
      have hT := congrFun (congrArg Prod.snd
        (signedPositiveFNCoordinates_apply (Equiv.refl _) sign hSign p)) j
      change sign j*(p.val.2 j + if j = i then t else 0) = (a p).val.2 j + if j = i then sign i*t else 0
      change (a p).val.2 j = sign j*p.val.2 j at hT
      rw [hT]
      by_cases h : j = i <;> simp [h,mul_add]
  have hkTwist (p : X) (i : Fin (pantsDimension g n)) (t : ℝ) :
      k (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (k p) t := by
    apply a.injective
    rw [hA,hA_twist,hA,hTwist]
  obtain ⟨e,he,hMeasure⟩ := exists_measured_adapted_physical_twist_chart k
    (a.symm.continuous.measurable.comp hf) hkLen hkTwist
  refine ⟨e.trans a.toMeasurableEquiv,funext fun p => ?_,?_⟩
  · change a (e p) = f p
    rw [show e p = k p from congrFun he p]
    exact hA p
  · exact (signedPositiveFNCoordinates_measurePreserving (Equiv.refl _) sign).comp hMeasure

end WP.V5.GenuineChildCut
