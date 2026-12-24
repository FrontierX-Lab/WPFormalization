import Papers.WP.Proof.Local.BorderedSource.ReferenceRootCuff

/-! Unoriented primitive representatives of one physical cut have identical
complements. The exact peripheral conjugacy class, rather than a chosen word
or lift, determines its incidence on the original shores. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.FN WP.V5.Local.CuspLabels
open WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut (axisSet_conjugate axisSet_inv)

theorem pslAxisTrace_eq_of_conjugateOrInverse {Γ : SurfaceGroup} (a b : PSLAxis Γ)
    (h : pslConjugateOrInverse a.deck b.deck) :
    pslAxisTrace Γ b = pslAxisTrace Γ a := by
  obtain ⟨g,hg⟩ := h
  have hAxis :
      axisSet (b.deck : PSL2) = (fun z : ℍ => (g : PSL2) • z) '' axisSet (a.deck : PSL2) := by
    rcases hg with hg | hg
    · rw [hg,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,axisSet_conjugate]
    · rw [hg,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv,
        axisSet_conjugate,axisSet_inv]
  simp only [pslAxisTrace,← axisSet_eq_range _ _ b.isometry _ b.period_pos b.translates,
    ← axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates,hAxis,image_image]
  exact congrArg (fun f : ℍ → OrbitSurface Γ => f '' axisSet (a.deck : PSL2))
    (funext (projection_smul Γ g))

private theorem exists_conjugate_mem_iff {G : Type*} [Group G] (K : Subgroup G) (p q : G)
    (h : ∃ d : G, q = d * p * d⁻¹) :
    (∃ g : G, g * p * g⁻¹ ∈ K) ↔ ∃ g : G, g * q * g⁻¹ ∈ K := by
  obtain ⟨d,rfl⟩ := h
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g * d⁻¹,?_⟩
    simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using hg
  · rintro ⟨g,hg⟩
    refine ⟨g * d,?_⟩
    simpa only [mul_inv_rev,mul_assoc] using hg

variable {Γ : SurfaceGroup} {m n : ℕ} {A : Fin m → PSLAxis Γ} {B : Fin n → PSLAxis Γ}

/-- Equal physical cut supports give equal based component stabilizers, even
when the primitive parametrizations of the cut walls are different. -/
theorem componentStabilizer_eq_of_cutOpen_eq (h : cutOpen Γ A = cutOpen Γ B)
    (x : ℍ) (hA : x ∈ cutOpen Γ A) (hB : x ∈ cutOpen Γ B) :
    componentStabilizer Γ A (ConnectedComponents.mk ⟨x,hA⟩) =
    componentStabilizer Γ B (ConnectedComponents.mk ⟨x,hB⟩) := by
  ext g
  rw [mem_componentStabilizer_iff_region,mem_componentStabilizer_iff_region]
  have hRegion :
      componentRegion Γ A (ConnectedComponents.mk ⟨x,hA⟩) =
      componentRegion Γ B (ConnectedComponents.mk ⟨x,hB⟩) := by
    rw [componentRegion_eq_componentIn Γ A _ ⟨x,hA⟩ rfl,
      componentRegion_eq_componentIn Γ B _ ⟨x,hB⟩ rfl]
    change connectedComponentIn (cutOpen Γ A) x = connectedComponentIn (cutOpen Γ B) x
    rw [h]
  rw [hRegion]

/-- Actual cusp and actual axial peripheral incidence persist on the same
based complementary region under independent conjugations of their words. -/
theorem same_cut_shore_peripheral_incidence {s : ℕ}
    (h : cutOpen Γ A = cutOpen Γ B) (hsA : IsSimpleCut Γ A) (hsB : IsSimpleCut Γ B)
    (P Q : PeripheralSystem Γ s) (p q : Deck Γ)
    (hCusps : ∀ j, ∃ d : Deck Γ, Q.generator j = d * P.generator j * d⁻¹)
    (hCuff : ∃ d : Deck Γ, q = d * p * d⁻¹)
    (hPrimP : IsPrimitiveDeck Γ p) (hPrimQ : IsPrimitiveDeck Γ q)
    (hAxP : IsAxial (p : PSL2)) (hAxQ : IsAxial (q : PSL2))
    (hAvoidP : axisSet (p : PSL2) ⊆ cutOpen Γ A)
    (hAvoidQ : axisSet (q : PSL2) ⊆ cutOpen Γ B)
    (x : ℍ) (hA : x ∈ cutOpen Γ A) (hB : x ∈ cutOpen Γ B)
    (r t : ℍ) (hr : r ∈ axisSet (p : PSL2)) (ht : t ∈ axisSet (q : PSL2)) :
    let cA : Vertex Γ A := ConnectedComponents.mk ⟨x,hA⟩
    let cB : Vertex Γ B := ConnectedComponents.mk ⟨x,hB⟩
    (∀ j, downstairsComponent Γ A (cuspVertex Γ A P j) = downstairsComponent Γ A cA ↔
      downstairsComponent Γ B (cuspVertex Γ B Q j) = downstairsComponent Γ B cB) ∧
    (downstairsComponent Γ A (ConnectedComponents.mk ⟨r,hAvoidP hr⟩) =
        downstairsComponent Γ A cA ↔
      downstairsComponent Γ B (ConnectedComponents.mk ⟨t,hAvoidQ ht⟩) =
        downstairsComponent Γ B cB) := by
  dsimp only
  have hStab := componentStabilizer_eq_of_cutOpen_eq h x hA hB
  constructor
  · intro j
    rw [label_assigned_iff Γ A P hsA, label_assigned_iff Γ B Q hsB,hStab]
    exact exists_conjugate_mem_iff _ _ _ (hCusps j)
  · have hP := axial_shore_iff_conjugate_stabilizer Γ A hsA p hPrimP hAxP hAvoidP r hr
      (ConnectedComponents.mk ⟨x,hA⟩)
    have hQ := axial_shore_iff_conjugate_stabilizer Γ B hsB q hPrimQ hAxQ hAvoidQ t ht
      (ConnectedComponents.mk ⟨x,hB⟩)
    dsimp only at hP hQ
    exact hP.trans ((show
      (∃ g : Deck Γ, g * p * g⁻¹ ∈ componentStabilizer Γ A (ConnectedComponents.mk ⟨x,hA⟩)) ↔
        ∃ g : Deck Γ, g * q * g⁻¹ ∈ componentStabilizer Γ B (ConnectedComponents.mk ⟨x,hB⟩) from by
        rw [hStab]
        exact exists_conjugate_mem_iff _ _ _ hCuff).trans hQ.symm)

end WP.V5.Local.BorderedSource
