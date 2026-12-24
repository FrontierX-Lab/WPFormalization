import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Papers.WP.Proof.Local.FullWindowGroups.ActualWindows
import Papers.WP.Proof.Geometry.ActualCompleteGeometricPrimitiveCount
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateArea
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence

/-! The topology labels of a classical WP source are the actual geometric
genus and cusp count of its fixed reference quotient. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.WPSource.ClassicalWPTypeSource

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Stage1.NativeQuotient

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : Stable g n}
  (S : ClassicalWPTypeSource B g n hs)

/-- The identity marking uses the reference deck inclusion on its own quotient. -/
def referenceMarking : MarkedRepresentation S.referencePeripheral := by
  let R := S.reference
  let ρ : Representation R := ⟨(Deck R.val).subtype⟩
  have hRange : ρ.hom.range = Deck R.val := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  let hd : DiscreteTopology ρ.hom.range := hRange.symm ▸ R.val.property.1
  let ht : TorsionFree ρ.hom.range := hRange.symm ▸ R.val.property.2
  have hImage : representationImage R ρ hd ht = R.val := by
    apply Subtype.ext
    apply WP.V5.Local.WindowGroup.states_eq_of_groups_eq
    exact hRange
  refine ⟨ρ, ⟨Subtype.val_injective, hd, ht, hImage.symm ▸ R.property, ?_, ?_⟩⟩
  · intro a
    rfl
  · exact ⟨Homeomorph.refl ℍ, isotopicToIdentity_refl, fun _ _ => rfl⟩

/-- The source condition at the identity marking identifies physical area,
including the Gauss--Bonnet normalization of the stated topology type. -/
theorem reference_quotient_area :
    area S.reference.val univ = ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) := by
  let ρ := S.referenceMarking
  let X := S.moduli (toUnmarkedClass ρ)
  let Γ := B.group g n hs X
  obtain ⟨c, hC, _⟩ := S.sameSource ρ
  have hGroup : Γ.val.group.map (MulAut.conj c).toMonoidHom = S.reference.val.val.group := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      change c * a * c⁻¹ ∈ Deck S.reference.val
      obtain ⟨b, hb⟩ := (hC a).mp ha
      rw [← hb]
      exact b.property
    · intro hz
      refine ⟨c⁻¹ * z * c, (hC _).mpr ?_, ?_⟩
      · have h : c * (c⁻¹ * z * c) * c⁻¹ = z := by group
        rw [h]
        exact ⟨⟨z, hz⟩, rfl⟩
      · change c * (c⁻¹ * z * c) * c⁻¹ = z
        group
  have hmp := WP.V5.Spectral.QuotientConjugacyProof.conjugatePoint_measurePreserving
    Γ S.reference.val c hGroup (B.geometry g n hs X) (quotientGeometrySpecification S.reference.val)
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, preimage_univ]
  exact B.actualArea g n hs X

/-- Any coherent SL lift has the very same physical reference total area. -/
theorem reference_lift_area (l : SL2Lift (Deck S.reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ =
      ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) := by
  have hmp := liftForward_measurePreserving S.reference.val l
  have h := S.reference_quotient_area
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, preimage_univ] at h
  exact h

theorem reference_lift_area_ne_top (l : SL2Lift (Deck S.reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤ := by
  rw [S.reference_lift_area l]
  exact ENNReal.ofReal_ne_top

/-- The reference core of a WP source of type (g,n) has the actual genus g. -/
theorem reference_lift_genus (l : SL2Lift (Deck S.reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) :
    geometricGenus l.group hf = g := by
  have hcusp : cuspNumber l.group = n :=
    WP.V5.Spectral.ActualCuspCountProof.actual_cuspClass_card S.reference.val l S.referencePeripheral
  have hgeom := actual_area_genus_cusps l.group hf
  rw [S.reference_lift_area l, hcusp] at hgeom
  have hsource : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hs
  have hcomplexity := geometricComplexity_pos l.group hf
  unfold geometricComplexity at hcomplexity
  rw [hcusp] at hcomplexity
  have hreal := congrArg ENNReal.toReal hgeom
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith)),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) hcomplexity.le)] at hreal
  have hcomplexityEq := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hreal
  have hG : (geometricGenus l.group hf : ℝ) = g := by linarith
  exact_mod_cast hG

end WP.V5.Local.WPSource.ClassicalWPTypeSource
