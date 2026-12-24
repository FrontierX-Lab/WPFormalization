import Papers.WP.Proof.AlgebraicGeometry.ActualIrrelevantIdealMap
import Papers.WP.Proof.AlgebraicGeometry.ActualHomogeneousQuotientLinearGrading
import Papers.WP.Proof.AlgebraicGeometry.ActualProjIrrelevantTorsionRemoval
import Papers.WP.Proof.AlgebraicGeometry.ActualProjRegularSectionsFromIrrelevantTorsion
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-! On the actual saturated quotient, regularity of an equation and the
dimension drop on the original projective scheme hold simultaneously. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace WP.AlgebraicGeometry

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]

/-- The original coordinate ring with its irrelevant power torsion removed. -/
abbrev actualProjSaturatedCoordinateRing :=
  A ⧸ (actualProjIrrelevantTorsionIdeal 𝒜).toIdeal

/-- The actual (K)-linear homogeneous components of the saturated ring. -/
abbrev actualProjSaturatedLinearGrade :
    ℕ → Submodule K (actualProjSaturatedCoordinateRing 𝒜) :=
  actualHomogeneousQuotientLinearGrade 𝒜 (actualProjIrrelevantTorsionIdeal 𝒜)

/-- The irrelevant ideal of the actual quotient grading has no common
nonzero annihilator in that quotient. -/
theorem actualProjSaturatedLinear_noIrrelevantAnnihilator [IsNoetherianRing A]
    (x : actualProjSaturatedCoordinateRing 𝒜)
    (hx : ∀ a ∈ (HomogeneousIdeal.irrelevant (actualProjSaturatedLinearGrade 𝒜)).toIdeal,
      a * x = 0) : x = 0 := by
  let J := (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  let I := actualProjIrrelevantTorsionIdeal 𝒜
  let q := actualHomogeneousQuotientLinearMk 𝒜 I
  have hMap : J.map (Ideal.Quotient.mk (actualIdealPowerTorsion J)) =
      (HomogeneousIdeal.irrelevant (actualProjSaturatedLinearGrade 𝒜)).toIdeal :=
    congrArg HomogeneousIdeal.toIdeal
      (actualIrrelevantIdeal_map_eq_of_surjective q Ideal.Quotient.mk_surjective)
  apply actualIdealPowerTorsion_quotient_noAnnihilator J x
  intro a ha
  rw [hMap] at ha
  exact hx a ha

/-- The (K)-linear saturated presentation is isomorphic to the literal
original Proj via its quotient map. -/
def actualProjSaturatedLinearIso [IsNoetherianRing A] :
    Proj (actualProjSaturatedLinearGrade 𝒜) ≅ Proj 𝒜 := by
  let I := actualProjIrrelevantTorsionIdeal 𝒜
  let f := actualProjMapOfSurjective (actualHomogeneousQuotientMk 𝒜 I)
    Ideal.Quotient.mk_surjective
  letI : IsIso f := actualProj_irrelevantTorsionQuotient_isIso 𝒜
  exact actualHomogeneousQuotientLinearProjIso 𝒜 I ≪≫ asIso f

/-- The isomorphism identifies the opens cut out by the original equation
and its actual image in the saturated quotient. -/
theorem actualProjSaturatedLinearIso_preimage_basicOpen [IsNoetherianRing A] (s : A) :
    (actualProjSaturatedLinearIso 𝒜).hom ⁻¹ᵁ Proj.basicOpen 𝒜 s =
      Proj.basicOpen (actualProjSaturatedLinearGrade 𝒜)
        (Ideal.Quotient.mk (actualProjIrrelevantTorsionIdeal 𝒜).toIdeal s) := by
  let I := actualProjIrrelevantTorsionIdeal 𝒜
  let q := actualHomogeneousQuotientLinearMk 𝒜 I
  have hHom : (actualProjSaturatedLinearIso 𝒜).hom =
      actualProjMapOfSurjective q Ideal.Quotient.mk_surjective :=
    actualHomogeneousQuotientLinearProjIso_hom_comp 𝒜 I
  calc
    _ = (actualProjMapOfSurjective q Ideal.Quotient.mk_surjective) ⁻¹ᵁ
          Proj.basicOpen 𝒜 s := congrArg (fun f => f ⁻¹ᵁ Proj.basicOpen 𝒜 s) hHom
    _ = _ := Proj.map_preimage_basicOpen q _ s

/-- Choose an original degree-(d) equation whose image is regular in the
saturated quotient and whose zero set lowers the dimension of the given
closed subset of the same original Proj. -/
theorem exists_actualProj_regularCut_after_saturation
    [Infinite K] [IsNoetherianRing A] [NoetherianSpace (Proj 𝒜)] (d : ℕ)
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ f : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (f : A))
    {C : Set (Proj 𝒜)} (hC : IsClosed C) {n : ℕ} (hDim : topologicalKrullDim C ≤ n) :
    ∃ s : 𝒜 d,
      IsRegular (Ideal.Quotient.mk (actualProjIrrelevantTorsionIdeal 𝒜).toIdeal (s : A)) ∧
      topologicalKrullDim {x : C | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (s : A)} < n := by
  let I := actualProjIrrelevantTorsionIdeal 𝒜
  let G := actualProjSaturatedLinearGrade 𝒜
  let q := actualHomogeneousQuotientLinearMk 𝒜 I
  let e := Scheme.homeoOfIso (actualProjSaturatedLinearIso 𝒜)
  let D : Set (Proj G) := e ⁻¹' C
  let eD : D ≃ₜ C := e.sets rfl
  let : NoetherianSpace (Proj G) := (noetherianSpace_iff_of_homeomorph e).mpr inferInstance
  have hD : IsClosed D := hC.preimage e.continuous
  have hDDim : topologicalKrullDim D ≤ n :=
    (IsHomeomorph.topologicalKrullDim_eq eD eD.isHomeomorph).trans_le hDim
  have hOpen (x : Proj G) (s : A) :
      x ∈ Proj.basicOpen G (q s) ↔ e x ∈ Proj.basicOpen 𝒜 s := by
    change x ∈ Proj.basicOpen (actualProjSaturatedLinearGrade 𝒜) (q s) ↔
      x ∈ ((actualProjSaturatedLinearIso 𝒜).hom ⁻¹ᵁ Proj.basicOpen 𝒜 s)
    rw [actualProjSaturatedLinearIso_preimage_basicOpen 𝒜 s]
    rfl
  have hBaseG (x : Proj G) : ∃ f : G d, x ∈ Proj.basicOpen G (f : A ⧸ I.toIdeal) := by
    obtain ⟨s, hs⟩ := hBasepointFree (e x)
    exact ⟨⟨q (s : A), q.2 s.property⟩, (hOpen x s).mpr hs⟩
  obtain ⟨f, hRegular, hCut⟩ := exists_actualProj_regularCut_decreases_closedDimension
    G d hBaseG (actualProjSaturatedLinear_noIrrelevantAnnihilator 𝒜) hD hDDim
  have hLift : ∃ s : A, s ∈ 𝒜 d ∧ q s = (f : A ⧸ I.toIdeal) := f.property
  obtain ⟨s, hs, hqs⟩ := hLift
  refine ⟨⟨s, hs⟩, ?_, ?_⟩
  · change IsRegular (q s)
    exact hqs.symm ▸ hRegular
  · let E : {x : D | (x : Proj G) ∉ Proj.basicOpen G (f : A ⧸ I.toIdeal)} ≃ₜ
        {x : C | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 s} :=
      eD.subtype fun x => by
        change ((x : Proj G) ∉ Proj.basicOpen G (f : A ⧸ I.toIdeal)) ↔
          e x ∉ Proj.basicOpen 𝒜 s
        exact hqs ▸ not_congr (hOpen x s)
    exact (IsHomeomorph.topologicalKrullDim_eq E E.isHomeomorph) ▸ hCut

end WP.AlgebraicGeometry
