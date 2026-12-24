import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffSeamChart

/-! The four external ends of the actual opened pants chamber retain
their distinct original cusp and signed cuff labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "V" b:max => sideVertex Δ κ hi hs hd b
local notation "M" v:max => markedIndex Δ F (lift Δ F v)
local notation "P" v:max => ConnectedComponents (ConvexDomain.boundary (groupAt Δ F v)
  (pieceDomain Δ F (lift Δ F v)))

/-- The intrinsic marked circles over all actual fine chambers read
exactly the original cusp labels and the signed cuff incidences. -/
def originalOrderedCutMarkedEndEquiv :
    (Σ v : Components Δ F, M v) ≃ Fin n ⊕ (Fin r × Fin 2) :=
  (Equiv.sigmaSumDistrib (fun v => P v)
    (fun v => ParabolicCuspClass (groupAt Δ F v))).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCongr
        ((globalCuspEquiv Δ F).trans β.symm) (markedSideEquiv Δ κ hi hs hd)))

private theorem originalOrderedCutMarkedEndEquiv_retained (e : Fin r) (b : Fin 2) :
    originalOrderedCutMarkedEndEquiv Δ κ hi hs hd β
      ⟨V (e,b),Sum.inl ((markedSideEquiv Δ κ hi hs hd).symm (e,b)).2⟩ =
        Sum.inr (e,b) := by
  change Sum.inr ((markedSideEquiv Δ κ hi hs hd)
    ((markedSideEquiv Δ κ hi hs hd).symm (e,b))) = _
  exact congrArg Sum.inr ((markedSideEquiv Δ κ hi hs hd).apply_symm_apply _)

/-- The nonretained ends of the two charts use four distinct native
labels. The old waist consumes its two original signed incidences. -/
theorem actual_ordered_external_shore_ends_injective
    (e : Fin r)
    (L : (b : Fin 2) → Fin 3 ≃ markedIndex Δ (orderedCut Δ κ)
      (lift Δ (orderedCut Δ κ) (sideVertex Δ κ hi hs hd (e,b))))
    (j : Fin 2 → Fin 3)
    (hNe : V (e,0) ≠ V (e,1))
    (hj : ∀ b, L b (j b) = Sum.inl ((markedSideEquiv Δ κ hi hs hd).symm (e,b)).2) :
    let label := fun p : (Σ b : Fin 2, {k : Fin 3 // k ≠ j b}) =>
      originalOrderedCutMarkedEndEquiv Δ κ hi hs hd β ⟨V (e,p.1),L p.1 p.2.val⟩
    Injective label ∧ ∀ p b, label p ≠ Sum.inr (e,b) := by
  let E := originalOrderedCutMarkedEndEquiv Δ κ hi hs hd β
  let F₀ := fun p : (Σ b : Fin 2, {k : Fin 3 // k ≠ j b}) => E ⟨V (e,p.1),L p.1 p.2.val⟩
  change Injective F₀ ∧ ∀ p b, F₀ p ≠ Sum.inr (e,b)
  have hV : Injective (fun b : Fin 2 => V (e,b)) := by
    intro b c h
    fin_cases b <;> fin_cases c
    · rfl
    · exact (hNe h).elim
    · exact (hNe h.symm).elim
    · rfl
  constructor
  · rintro ⟨b,p⟩ ⟨c,q⟩ h
    have he := E.injective h
    have hb : b = c := hV (congrArg (fun u : (Σ v : Components Δ F, M v) => u.1) he)
    subst c
    have hL : L b p.val = L b q.val := (Sigma.mk.inj_iff.mp he).2.eq
    obtain rfl : p = q := Subtype.ext ((L b).injective hL)
    rfl
  · rintro ⟨b,p⟩ c h
    have hRetained : E ⟨V (e,c),L c (j c)⟩ = Sum.inr (e,c) := by
      rw [hj c]
      exact originalOrderedCutMarkedEndEquiv_retained Δ κ hi hs hd β e c
    have he := E.injective (h.trans hRetained.symm)
    have hb : b = c := hV (congrArg (fun u : (Σ v : Components Δ F, M v) => u.1) he)
    subst c
    have hL : L b p.val = L b (j b) := (Sigma.mk.inj_iff.mp he).2.eq
    exact p.property ((L b).injective hL)

#print axioms originalOrderedCutMarkedEndEquiv
#print axioms actual_ordered_external_shore_ends_injective

end WP.V5.BoundaryRelabelProposal
