import Papers.WP.Proof.External.Classical.HuangAllFaceOrbitalBorel
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The cusp-first length face gives the actual fixed-fibre Borel functions
and the normalized signed orbital integral on the original WP slices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.AllFaceOrbital

open Set MeasureTheory ProbabilityTheory
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

private def cuspSlots (a k : ℕ) : Set (Fin (a + k)) := {i | i.val < a}

private def positiveLengthFace {a k : ℕ} (x : {x : Fin k → ℝ // ∀ i, 0 < x i}) :
    LengthFace (a + k) (cuspSlots a k) :=
  ⟨carrierBoundaryLengths a x.val, fun i => Fin.addCases
    (fun j => ⟨fun _ => by simp [carrierBoundaryLengths], fun h => (h j.isLt).elim⟩)
    (fun j =>
      ⟨fun hj => by
         have hj' : a + j.val < a := hj
         omega,
       fun _ => by simpa [carrierBoundaryLengths] using x.property j⟩) i⟩

private theorem measurable_positiveLengthFace (a k : ℕ) :
    Measurable (positiveLengthFace (a := a) (k := k)) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [carrierBoundaryLengths, Fin.append_left]
    exact measurable_const
  · simp only [carrierBoundaryLengths, Fin.append_right]
    exact (measurable_pi_apply j).comp measurable_subtype_coe

private lemma map_conj_one (Γ : Subgroup PSL2) :
    Γ.map (MulAut.conj (1 : PSL2)).toMonoidHom = Γ := by
  have he : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
    ext z
    change (1 : PSL2) * z * (1 : PSL2)⁻¹ = z
    simp
  rw [he, Subgroup.map_id]

private def identityFaceSelection
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
    (h a k : ℕ) (st : WP.Stable h (a + k)) :
    FaceSourceSelection W h a k st (cuspSlots a k) (Equiv.refl _) := by
  classical
  let R := (W.typeData h (a + k) st).referencePeripheral
  have pick (t : TotalRepresentation R (cuspSlots a k)) :
      ∃ r : MarkedRepresentation (W.typeData h (a + k) st).referencePeripheral
        (carrierBoundaryLengths a (sortedSlots (Equiv.refl _) t.val.1)),
        t.val.2.hom.range = (markedImage r).val.group := by
    have he := sorted_vector (Equiv.refl _) (fun _ => Iff.rfl) t.val.1
    change t.val.1.val = _ at he
    rw [← he]
    exact ⟨⟨t.val.2, t.property⟩, rfl⟩
  choose r hr using pick
  exact ⟨r, fun _ => 1, fun t => (map_conj_one _).trans (hr t)⟩

/-- Joint normalized fibre measurability and measurability of the literal
summand on every original fixed-length moduli space. -/
theorem measurable_cusp_first_intrinsic_fibre
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u, v, w} G)
    (N : NativeBorderedFamilySource S M)
    (h a k : ℕ) (st : WP.Stable h (a + k)) (hk : 1 ≤ k)
    (f : ℝ → ℝ) (T B₀ : ℝ) (hf : HuangTest f T B₀) :
    Measurable (fun x : Fin k → ℝ => huangCarrierFibre G M h a k st x f T) ∧
      ∀ (x : Fin k → ℝ) (hx : ∀ i, 0 < x i),
        Measurable (fun X => huangFillingOrbital (M.realize h a k st x hx X) f T) := by
  classical
  let Z := cuspSlots a k
  let R := (W.typeData h (a + k) st).referencePeripheral
  let d := identityFaceSelection W h a k st
  let V := TotalModuli R Z
  let F : V → ℝ := faceOrbital W h a k st Z (Equiv.refl _) (fun _ => Iff.rfl) d S M N f T
  have hF : Measurable F := Classical.actual_all_face_joint_borel W S M N
    h a k st hk Z (Equiv.refl _) (fun _ => Iff.rfl) d f T B₀ hf
  let U := {x : Fin k → ℝ | ∀ i, 0 < x i}
  let L (x : U) : LengthFace (a + k) Z := positiveLengthFace x
  let D := S.typeSource h (a + k) st
  let J := S.joint h (a + k) st Z
  let j (x : U) (X : G.Moduli h (a + k) (carrierBoundaryLengths a x.val)) : V :=
    moduliSlice R (L x) ((D.toOriginal (L x).val (L x).nonnegative).symm X)
  have hj (x : U) : Measurable (j x) :=
    (measurable_moduliSlice R (L x)).comp (D.toOriginal (L x).val (L x).nonnegative).symm.measurable
  have hVal (x : U) (X : G.Moduli h (a + k) (carrierBoundaryLengths a x.val)) :
      F (j x X) = huangFillingOrbital (M.realize h a k st x.val x.property X) f T := by
    let E := D.toOriginal (L x).val (L x).nonnegative
    obtain ⟨rho, hrho⟩ : ∃ r, toModuli r = E.symm X := Quot.exists_rep (E.symm X)
    let t : TotalRepresentation R Z := ⟨(L x, rho.val), rho.property⟩
    let p : MarkedCarrierPoint W := ⟨h, a, k, st, x.val, x.property, rho⟩
    have hgroup : t.val.2.hom.range.map (MulAut.conj (1 : PSL2)).toMonoidHom =
        (markedImage p.representation).val.group := by
      change rho.val.hom.range.map (MulAut.conj (1 : PSL2)).toMonoidHom = rho.val.hom.range
      exact map_conj_one _
    have hv := faceOrbital_group_value W h a k st Z (Equiv.refl _) (fun _ => Iff.rfl)
      d S M N t p 1 hgroup f T
    have hX : E (toModuli rho) = X := by rw [hrho, E.apply_symm_apply]
    change F (moduliSlice R (L x) (E.symm X)) = _
    rw [← hrho]
    change F (Quot.mk _ t) = _
    calc
      _ = huangFillingOrbital (p.surface S M) f T := hv
      _ = _ := by
        change huangFillingOrbital (M.realize h a k st x.val x.property (E (toModuli rho))) f T = _
        rw [hX]
  refine ⟨?_, ?_⟩
  swap
  · intro x hx
    rw [← funext (hVal ⟨x, hx⟩)]
    exact hF.comp (hj ⟨x, hx⟩)
  let K : Kernel U V := J.precompose L (measurable_positiveLengthFace a k)
  have hMap (x : U) :
      (G.wpMeasure h (a + k) (carrierBoundaryLengths a x.val)).map (j x) = K x := by
    let E := D.toOriginal (L x).val (L x).nonnegative
    rw [show G.wpMeasure h (a + k) (carrierBoundaryLengths a x.val) =
      (D.family.measure (L x).val (L x).nonnegative).map E from
        (D.measure_map (L x).val (L x).nonnegative).symm,
      Measure.map_map (hj x) E.measurable]
    have he : j x ∘ E = moduliSlice R (L x) := by
      funext y
      change moduliSlice R (L x) (E.symm (E y)) = _
      rw [E.symm_apply_apply]
    rw [he]
    rfl
  have hInt : Measurable (fun x : U => ∫ y, F y ∂K x) :=
    hF.stronglyMeasurable.integral_kernel.measurable
  have hMass : Measurable (fun x : U => ((K x) univ).toReal) :=
    (K.measurable_coe MeasurableSet.univ).ennreal_toReal
  have hU : MeasurableSet U := by
    change MeasurableSet {x : Fin k → ℝ | ∀ i, 0 < x i}
    rw [show {x : Fin k → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin k, {x | 0 < x i} by
      ext x; simp]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  apply measurable_of_restrict_of_restrict_compl hU
  · have he : U.domRestrict (fun x => huangCarrierFibre G M h a k st x f T) =
        (fun x : U => (∫ y, F y ∂K x) / ((K x) univ).toReal) := by
      funext x
      rw [← hMap x, integral_map (hj x).aemeasurable hF.stronglyMeasurable.aestronglyMeasurable,
        Measure.map_apply (hj x) MeasurableSet.univ, preimage_univ]
      have hx : ∀ i : Fin k, 0 < x.val i := x.property
      simp only [Set.domRestrict, huangCarrierFibre, dite_eq_left hx, hVal, wpVolume]
    rw [he]
    exact hInt.div hMass
  · have he : Uᶜ.domRestrict (fun x => huangCarrierFibre G M h a k st x f T) = fun _ => 0 := by
      funext x
      exact dite_eq_right x.property
    rw [he]
    exact measurable_const

end WP.V5.AllFaceOrbital
