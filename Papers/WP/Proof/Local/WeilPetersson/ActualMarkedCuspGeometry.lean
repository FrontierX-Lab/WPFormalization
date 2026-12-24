import Papers.WP.Proof.Local.WeilPetersson.LabelledCusps
import Papers.WP.Proof.Local.WeilPetersson.ActualGeometricMarkingGroup
import Papers.WP.Proof.Spectral.Cusps.CanonicalCofiniteAtlas
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence

/-! Actual labelled cusp geometry of the original marked image, using
the given positive peripheral generators in the complete cofinite atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.WPSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving.Cusps WP.V5.Spectral.ActualCuspCountProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}

/-- The faithful original marking identifies the reference deck group
with the entire represented deck group. -/
def markedImageDeckEquiv (ρ : FN.MarkedRepresentation P) : Deck R.val ≃* Deck (FN.markedImage ρ) :=
  MulEquiv.ofBijective ρ.val.hom.rangeRestrict
    ⟨fun _ _ h => ρ.property.faithful (congrArg Subtype.val h),
      ρ.val.hom.rangeRestrict_surjective⟩

/-- The original marking transports every literal oriented peripheral
word and enumerates all parabolic ends of its actual image. -/
def markedImagePeripheral (ρ : FN.MarkedRepresentation P) :
    PeripheralSystem (FN.markedImage ρ) n := by
  let E := markedImageDeckEquiv ρ
  have hPar (b : Deck R.val) : IsParabolicPSL (E b : PSL2) ↔ IsParabolicPSL (b : PSL2) :=
    ρ.property.typePreserving b
  refine ⟨E ∘ P.generator, fun i => (hPar _).mpr (P.parabolic i),
    fun i => ⟨?_,?_⟩, ?_, ?_⟩
  · intro h
    exact (P.primitive _).1 (E.injective (h.trans E.map_one.symm))
  · intro b m hm h
    exact (P.primitive _).2 (E.symm b) m hm (by
      simpa only [Function.comp_apply,map_pow,MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]
        using congrArg E.symm h)
  · intro i j h
    rintro ⟨b,hb | hb⟩
    · exact P.distinct i j h ⟨E.symm b,Or.inl (by
        simpa only [Function.comp_apply,map_mul,map_inv,MulEquiv.symm_apply_apply]
          using congrArg E.symm hb)⟩
    · exact P.distinct i j h ⟨E.symm b,Or.inr (by
        simpa only [Function.comp_apply,map_mul,map_inv,MulEquiv.symm_apply_apply]
          using congrArg E.symm hb)⟩
  · intro a
    obtain ⟨b,rfl⟩ := E.surjective a
    rw [hPar b,P.complete b]
    constructor
    · rintro ⟨i,d,k,hk,hb⟩
      refine ⟨i,E d,k,hk,?_⟩
      simpa only [map_mul,map_zpow,map_inv,Function.comp_apply] using congrArg E hb
    · rintro ⟨i,d,k,hk,hb⟩
      exact ⟨i,E.symm d,k,hk,by
        simpa only [map_mul,map_zpow,map_inv,Function.comp_apply,MulEquiv.symm_apply_apply]
          using congrArg E.symm hb⟩

@[simp] theorem markedImagePeripheral_generator (ρ : FN.MarkedRepresentation P) (i : Fin n) :
    (markedImagePeripheral ρ).generator i = markedImageDeckEquiv ρ (P.generator i) := rfl

/-- The actual image of the selected class is identified with any
geometrically equivalent original marked representative, including labels. -/
theorem sameLabelledSource_markedImage_of_markingOrbit
    {ρ σ : FN.MarkedRepresentation P} (h : MarkingOrbit ρ σ) :
    IsSameLabelledSource P ρ (FN.markedImage σ) (markedImagePeripheral σ) := by
  obtain ⟨g,hG,hFrame⟩ := (actualOrbitDictionary P ρ σ).mp h
  exact ⟨g,hG,hFrame⟩

open WP.V5.Stage1.CoherentLift in
/-- The given complete physical labels define the literal atlas on their
original cofinite quotient whenever their oriented words are positively framed. -/
def labelledCuspGeometryOfPositiveFrames (Γ : CofiniteSurfaceGroup)
    (Q : PeripheralSystem Γ.val n) (l : SL2Lift (Deck Γ.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group Set.univ ≠ ⊤)
    (F : Fin n → SL(2, ℝ))
    (hF : ∀ j, inFrame (F j) (peripheralLift Γ.val l Q j) = unipotent 1 ∨
      inFrame (F j) (peripheralLift Γ.val l Q j) = -unipotent 1) :
    LabelledCuspGeometry Γ.val n := by
  let A := cofiniteCuspAtlasOfUnitFrames l.group hf (peripheralCuspClassEquiv Γ.val l Q)
    (peripheralPrimitive Γ.val l Q) F (fun _ => rfl) hF
  exact ⟨l,inferInstance,inferInstance,A,Equiv.refl _,Q,fun j =>
    congrArg Subtype.val (peripheralLift_project Γ.val l Q j).symm⟩

end WP.V5.Local.WPSource
