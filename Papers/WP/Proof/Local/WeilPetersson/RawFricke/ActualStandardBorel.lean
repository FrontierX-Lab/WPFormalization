import Papers.WP.Proof.Local.WeilPetersson.RawFricke.AnalyticQuotientTypes
import Papers.WP.Proof.Local.BorderedSource.OrientedCofiniteQuotientLift

/-! The actual reference topological type is a Borel saturated image
criterion for geometric marking on the original mixed Fricke face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP

variable (R : CofiniteSurfaceGroup)

private def canonicalReferenceRepresentation : FaithfulDiscreteRepresentation R := by
  let rho : Representation R := ⟨(Deck R.val).subtype⟩
  have hFaithful : Injective rho.hom := Subtype.val_injective
  have hDiscrete : DiscreteTopology rho.hom.range := by
    change DiscreteTopology (Deck R.val).subtype.range
    rw [Subgroup.range_subtype]
    infer_instance
  exact ⟨rho,hFaithful,hDiscrete⟩

private theorem exists_canonicalReference_quotient_homeomorph :
    Nonempty (OrbitSurface R.val ≃ₜ
      OrbitSurface (representedSurface R (canonicalReferenceRepresentation R))) := by
  let V := canonicalReferenceRepresentation R
  let e := representedDeckEquiv R V
  have hE (a : Deck R.val) (z : ℍ) : (Homeomorph.refl ℍ) ((a : PSL2) • z) =
      (e a : PSL2) • (Homeomorph.refl ℍ) z := rfl
  obtain ⟨H,_⟩ := exists_original_PSL_quotient_homeomorph_of_equivariant R.val
    (representedSurface R V) (Homeomorph.refl ℍ) e hE
  exact ⟨H⟩

/-- The exact raw mixed Fricke face is standard Borel in the original
subtype topology: the reference quotient class is Borel, and its
oriented marking is recovered by the countable source changes. -/
theorem actual_totalRepresentation_standardBorel
    {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n)) :
    @StandardBorelSpace (TotalRepresentation P Z) (borel (TotalRepresentation P Z)) := by
  let A := canonicalReferenceRepresentation R
  let B := representedQuotientType R A
  obtain ⟨I⟩ := exists_canonicalReference_quotient_homeomorph R
  apply actual_totalRepresentation_standardBorel_of_saturated R P Z B
    (measurableSet_representedQuotientType R A)
  · rintro rho ⟨hρ,_⟩
    exact hρ.1
  · rintro rho ⟨hρ,⟨H⟩⟩
    let T := representedSurface R ⟨rho,hρ⟩
    obtain ⟨F,e,hIso,hF⟩ := exists_oriented_cofinite_reference_marking R T (I.trans H)
    let sigma : Representation R := ⟨(Deck T).subtype.comp e.toMonoidHom⟩
    refine ⟨sigma,Subtype.val_injective.comp e.injective,?_,F,hIso,hF⟩
    change Deck T = sigma.hom.range
    ext g
    constructor
    · intro hg
      let b : Deck T := ⟨g,hg⟩
      obtain ⟨a,ha⟩ := e.surjective b
      exact ⟨a,congrArg Subtype.val ha⟩
    · rintro ⟨a,rfl⟩
      exact (e a).property
  · intro x hx hGeo
    have hFaithful : Injective x.2.hom := hx.1
    have hDiscrete : DiscreteTopology x.2.hom.range := hx.2.1
    have hFD : x.2 ∈ faithfulDiscreteLocus R := ⟨hFaithful,hDiscrete⟩
    let r : FaithfulDiscreteRepresentation R := ⟨x.2,hFD⟩
    let T := representedSurface R r
    let e := representedDeckEquiv R r
    obtain ⟨F,_,hF⟩ := hGeo
    have hE (a : Deck R.val) (z : ℍ) : F ((a : PSL2) • z) = (e a : PSL2) • F z := hF a z
    obtain ⟨H,_⟩ := exists_original_PSL_quotient_homeomorph_of_equivariant R.val T F e hE
    exact ⟨hFD,⟨I.symm.trans H⟩⟩

end WP.V5.Local.BorderedSource
