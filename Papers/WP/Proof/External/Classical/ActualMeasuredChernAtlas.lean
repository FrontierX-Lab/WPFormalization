import Papers.WP.Proof.External.Classical.ActualShiftedMassFromLocalForms
import Papers.WP.Proof.External.Classical.ActualCommonWPAndPencil

/-! A single finite chart complex, fixed line bundles and connections are
used for every length. Only the last forms and local densities can vary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.External.TopPairing

open WP.Geometry.Cohomology WP.AlgebraicGeometry MeasureTheory Set

variable {g n : ℕ} {Q : (Fin n → ℝ) → Type} [∀ L, MeasurableSpace (Q L)]

def cotangentForm {ι A : Type} {d : ℕ}
    {C : OpenSmoothChartArrows ι A (RealChartPoint d)}
    {B : OpenComplexLineFrames C} (D : OpenComplexLineConnection C B) : C.closedForms 2 :=
  ⟨D.curvature, D.differential_curvature⟩

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the two quotient presentations of the marked Chern classes.
set_option maxHeartbeats 1500000 in
-- Use a single dependent chart complex for the intersection and all length slices.
def MeasuredChernAtlas (D : DMClasses.{0} g n) (ν : ∀ L, Measure (Q L)) : Prop :=
  ∃ (ι A : Type) (_ : Fintype ι)
    (C : OpenSmoothChartArrows ι A (RealChartPoint (2 * dimension g n)))
    (P : OpenAtlasIntegralCutoff C) (G : ι → Type) (_ : ∀ i, Fintype (G i))
    (_ : ∀ i, Nonempty (G i))
    (hS : C.exactForms (2 * dimension g n) ≤
      LinearMap.ker ((P.topIntegral G).comp (C.closedForms (2 * dimension g n)).subtype))
    (B : OpenComplexLineFrames C) (K : OpenComplexLineConnection C B)
    (M : Fin n → OpenComplexLineFrames C) (J : ∀ i, OpenComplexLineConnection C (M i))
    (w : C.closedForms 2) (η : C.forms 1)
    (h : C.differential 1 η = w.val - (2 * Real.pi ^ 2) • K.curvature),
    D = C.actualDMClasses (P.cohomologyTopIntegral G hS) K.firstChernQuotient
      ((C.exactForms 2).mkQ w) (fun i => (J i).firstChernQuotient)
      (actualCurvatureComparison K w η h) ∧
    ∀ L : Fin n → ℝ, (∀ i, 0 ≤ L i) → IsFiniteMeasure (ν L) ∧
      ∃ (Ω : C.closedForms 2) (ξ : C.forms 1),
        C.differential 1 ξ = Ω.val -
          (w + ∑ i, (L i ^ 2 / 2) • cotangentForm (J i)).val ∧
        P.LocalVolumeComparison G (ν L) (C.symplecticPower Ω (dimension g n)).val
          (dimension g n).factorial

set_option synthInstance.maxHeartbeats 160000 in
-- Identify marked Chern representatives in the common quotient.
set_option maxHeartbeats 4400000 in
-- Transport the full dependent algebra and integral in the given family.
theorem MeasuredChernAtlas.mass {D : DMClasses.{0} g n} {ν : ∀ L, Measure (Q L)}
    (A : MeasuredChernAtlas D ν) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ν L univ ≠ ⊤ ∧ (ν L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial := by
  obtain ⟨ι, α, _, C, P, G, _, _, hS, B, K, M, J, w, η, h, hD, hvol⟩ := A
  obtain ⟨_, Ω, ξ, he, hv⟩ := hvol L hL
  refine ⟨measure_ne_top _ _, ?_⟩
  subst D
  exact P.shifted_mass_of_local_forms (g := g) G (ν L) hS
    K.firstChernQuotient w Ω (fun i => cotangentForm (J i))
    (actualCurvatureComparison K w η h) L ξ he hv

end WP.External.TopPairing
