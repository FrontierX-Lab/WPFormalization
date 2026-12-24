import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SurfaceMarkedPointMotion
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.Charts
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence

/-! Relative point matching on the actual filled hyperbolic quotient. The
ambient homeomorphism preserves the actual old quotient as an open subspace. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Function Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.ActualCuspCountProof

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private def oldPointHomeomorph : OrbitSurface Γ ≃ₜ range (oldPoint Γ) :=
  (oldPoint_isOpenEmbedding Γ).isEmbedding.toHomeomorph

theorem exists_filled_homeomorph_permuting_centers {ι : Type*} [Fintype ι]
    (c : ι ≃ ParabolicCuspClass Γ) (σ : Equiv.Perm ι)
    (fixedPoints : Set (OrbitSurface Γ)) (hProtected : fixedPoints.Finite) :
    ∃ (F : FilledPoint Γ ≃ₜ FilledPoint Γ) (f : OrbitSurface Γ ≃ₜ OrbitSurface Γ)
      (U : Set (FilledPoint Γ)), IsOpen U ∧ oldPoint Γ '' fixedPoints ⊆ U ∧
      (∀ y ∈ U, F y = y) ∧
      (∀ y, F (oldPoint Γ y) = oldPoint Γ (f y)) ∧
      (∀ i, F (newPoint Γ (c i)) = newPoint Γ (c (σ i))) := by
  let S := oldPoint Γ '' fixedPoints
  let a : ι → FilledPoint Γ := fun i => newPoint Γ (c i)
  have ha : Injective a := Sum.inr_injective.comp c.injective
  have ha0 (i : ι) : a i ∈ (univ : Set (FilledPoint Γ)) \ S := by
    refine ⟨mem_univ _,?_⟩
    rintro ⟨y,_,hy⟩
    change Sum.inl y = Sum.inr (c i) at hy
    cases hy
  obtain ⟨F,K,hK,hKS,hFix,hNew⟩ := WP.Topology.SurfaceMarkedPointMotion.exists_homeomorph_matching_marks
    univ isOpen_univ isPreconnected_univ S (hProtected.image _) a (a ∘ σ) ha
    (ha.comp σ.injective) ha0 (fun i => ha0 (σ i))
  have hCenters (z : FilledPoint Γ) : z ∈ AddedCenters Γ ↔ F z ∈ AddedCenters Γ := by
    constructor
    · rintro ⟨d,rfl⟩
      obtain ⟨i,rfl⟩ := c.surjective d
      exact ⟨c (σ i),(hNew i).symm⟩
    · rintro ⟨d,hd⟩
      obtain ⟨j,rfl⟩ := c.surjective d
      obtain ⟨i,rfl⟩ := σ.surjective j
      exact ⟨c i,F.injective ((hNew i).trans hd)⟩
  have hOld (z : FilledPoint Γ) : z ∈ range (oldPoint Γ) ↔ F z ∈ range (oldPoint Γ) := by
    rw [addedCenters_eq_compl_old] at hCenters
    exact not_iff_not.mp (hCenters z)
  let e := oldPointHomeomorph Γ
  let f := (e.trans (F.subtype hOld)).trans e.symm
  refine ⟨F,f,Kᶜ,hK.isClosed.isOpen_compl,?_,fun _ hz => hFix hz,?_,hNew⟩
  · exact fun _ hz => fun h => (hKS h).2 hz
  · intro y
    have hVal (y' : OrbitSurface Γ) : (e y' : FilledPoint Γ) = oldPoint Γ y' := rfl
    have h := congrArg Subtype.val (e.apply_symm_apply (F.subtype hOld (e y)))
    exact (show oldPoint Γ (f y) = F (oldPoint Γ y) from h).symm

theorem exists_reference_filled_homeomorph_permuting_peripheral_labels
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (σ : Equiv.Perm (Fin n)) (x : OrbitSurface l.group) :
    ∃ (F : FilledPoint l.group ≃ₜ FilledPoint l.group)
      (f : OrbitSurface l.group ≃ₜ OrbitSurface l.group),
      (∀ᶠ y in 𝓝 x, f y = y) ∧
      (∀ y, F (oldPoint l.group y) = oldPoint l.group (f y)) ∧
      ∀ i, F (newPoint l.group (peripheralCuspClass R.val l P i)) =
        newPoint l.group (peripheralCuspClass R.val l P (σ i)) := by
  let c := peripheralCuspClassEquiv R.val l P
  obtain ⟨F,f,U,hU,hSU,hFix,hOld,hNew⟩ :=
    exists_filled_homeomorph_permuting_centers l.group c σ {x} (finite_singleton x)
  have hNear : ∀ᶠ y in 𝓝 x, oldPoint l.group y ∈ U :=
    (hU.preimage (continuous_oldPoint l.group)).mem_nhds (hSU ⟨x,mem_singleton _,rfl⟩)
  refine ⟨F,f,?_ ,hOld,hNew⟩
  filter_upwards [hNear] with y hy
  exact Sum.inl_injective ((hOld y).symm.trans (hFix _ hy))

#print axioms exists_filled_homeomorph_permuting_centers
#print axioms exists_reference_filled_homeomorph_permuting_peripheral_labels

end WP.V5.Local.BorderedSource
