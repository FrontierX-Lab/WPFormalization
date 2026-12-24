import Papers.WP.Proof.Local.ConformalWitness.BadCapAnchor.FromRootMean
import Papers.WP.Proof.Local.AreaRootedClasses.ReRooting

/-! Joint Borelness of infinite bad-cap multiplicity follows from the
root count and the actual group/frame change. There is no separate
joint Borel assumption at this step of (X.4). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.BadCapAnchor

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedClasses WP.V5.Local.TupleIntegral
open WP.V5.Spectral.QuotientConjugacyProof

theorem capMultiplicity_eq_top_iff (Γ : SurfaceGroup) (Caps : Set (Set (OrbitSurface Γ)))
    (q : OrbitSurface Γ) :
    capMultiplicity Γ Caps q = ⊤ ↔ ({A ∈ Caps | q ∈ A}).Infinite := by
  unfold capMultiplicity
  by_cases h : ({A ∈ Caps | q ∈ A}).Infinite
  · rw [Set.encard_eq_top h, ENat.toENNReal_top]
    simp only [h]
  · have hf := Set.not_infinite.mp h
    rw [← ENat.natCast_toNat hf.encard_lt_top.ne]
    simp [h]

/-- An isometry-invariant pointed event is jointly Borel on physical lifts
when its restriction to the root is Borel on the space of surface groups. -/
theorem measurableSet_pointed_pullback_of_root
    (C : QuotientClassicalGeometry)
    (Z : ∀ Γ : SurfaceGroup, Set (OrbitSurface Γ))
    (hCov : ∀ Γ Δ : SurfaceGroup,
      let := metricSpaceFromSpecification Γ (C.geometry Γ)
      let := metricSpaceFromSpecification Δ (C.geometry Δ)
      ∀ e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ, MeasurePreserving e (area Γ) (area Δ) →
        ∀ q : OrbitSurface Γ, e q ∈ Z Δ ↔ q ∈ Z Γ)
    (hRoot : MeasurableSet {Γ : SurfaceGroup | root Γ ∈ Z Γ}) :
    MeasurableSet {p : SurfaceGroup × ℍ | projection p.1 p.2 ∈ Z p.1} := by
  let F (p : SurfaceGroup × ℍ) := reframedSurface p.1 (modelFrame (p.2, 0))
  let J (p : SurfaceGroup × ℍ) : SurfaceGroup × (ℍ × ℝ) := (p.1, p.2, 0)
  have hRest : Measurable (fun p : SurfaceGroup × ℍ => (p.2, (0 : ℝ))) :=
    measurable_snd.prodMk measurable_const
  have hJ : Measurable J := measurable_fst.prodMk hRest
  have hF : Measurable F := by
    change Measurable ((fun p : SurfaceGroup × (ℍ × ℝ) => reframedSurface p.1 (modelFrame p.2)) ∘ J)
    exact measurable_coordinateSurface.comp hJ
  have hEq : {p : SurfaceGroup × ℍ | projection p.1 p.2 ∈ Z p.1} =
      F ⁻¹' {Γ : SurfaceGroup | root Γ ∈ Z Γ} := by
    ext p
    let Γ := p.1
    let z := p.2
    let b := modelFrame (z, (0 : ℝ))
    let Δ := reframedSurface Γ b
    let := metricSpaceFromSpecification Γ (C.geometry Γ)
    let := metricSpaceFromSpecification Δ (C.geometry Δ)
    let e := conjugatePointIsometry Γ Δ b⁻¹ (reframed_group_map Γ b)
      (C.geometry Γ) (C.geometry Δ)
    have hE := conjugatePoint_measurePreserving Γ Δ b⁻¹ (reframed_group_map Γ b)
      (C.geometry Γ) (C.geometry Δ)
    have hRootE : e (projection Γ z) = root Δ := by
      change conjugatePoint Γ Δ b⁻¹ (reframed_group_map Γ b) (projection Γ z) =
        projection Δ UpperHalfPlane.I
      rw [conjugatePoint_projection]
      have hb : b • UpperHalfPlane.I = z := modelFrame_smul_I (z, (0 : ℝ))
      rw [← hb, inv_smul_smul]
    have he := hCov Γ Δ e hE (projection Γ z)
    rw [hRootE] at he
    exact he.symm
  rw [hEq]
  exact hRoot.preimage hF

/-- The actual cap multiplicity at an arbitrary quotient point can be
tested for infinitude by rooting the conjugate group at the identity. -/
theorem measurableSet_infinite_capMultiplicity_of_root
    (C : QuotientClassicalGeometry)
    (Caps : ∀ Γ : SurfaceGroup, Set (Set (OrbitSurface Γ)))
    (hCov : ∀ Γ Δ : SurfaceGroup,
      let := metricSpaceFromSpecification Γ (C.geometry Γ)
      let := metricSpaceFromSpecification Δ (C.geometry Δ)
      ∀ e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ, MeasurePreserving e (area Γ) (area Δ) →
        ∀ q : OrbitSurface Γ, ({A ∈ Caps Δ | e q ∈ A}).Infinite ↔ ({A ∈ Caps Γ | q ∈ A}).Infinite)
    (hRoot : Measurable (fun Γ => capMultiplicity Γ (Caps Γ) (root Γ))) :
    MeasurableSet {p : SurfaceGroup × ℍ | {A ∈ Caps p.1 | projection p.1 p.2 ∈ A}.Infinite} := by
  refine measurableSet_pointed_pullback_of_root C (fun Γ => {q | {A ∈ Caps Γ | q ∈ A}.Infinite})
    hCov ?_
  simp_rw [mem_ofPred_eq, ← capMultiplicity_eq_top_iff]
  exact measurableSet_eq_fun hRoot measurable_const

end WP.V5.Local.ConformalWitness.BadCapAnchor
