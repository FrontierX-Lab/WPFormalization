import Papers.WP.Proof.Local.DisjointCarriers.ContinuousReferencePantsGraph

/-! The continuous moving placement uses the specified normalized tree
at its base, keeping the original based cuff words in the same gauge. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.RandomGeometry.PlanarCut GraphSeam

/-- The root placement and the originally labelled edge equations
uniquely determine the placement, also when the motion group is noncommutative. -/
theorem placement_on_original_labelled_tree_unique {n r : ℕ} (D : MulticurveCutData n r)
    {K : Type*} [Group K] (T : SimpleGraph (Fin D.components)) (hT : T.IsTree)
    (label : T.edgeSet → Fin r) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (root : Fin D.components) (g : Fin r → K) {q u : Fin D.components → K}
    (hqRoot : q root = 1) (huRoot : u root = 1)
    (hq : ∀ e, q (D.edgeVertex (label e, 1)) * g (label e) =
      q (D.edgeVertex (label e, 0)))
    (hu : ∀ e, u (D.edgeVertex (label e, 1)) * g (label e) =
      u (D.edgeVertex (label e, 0))) : q = u := by
  have hStep {a b : Fin D.components} (h : T.Adj a b) (ha : q a = u a) : q b = u b := by
    let e : T.edgeSet := ⟨s(a,b), T.mem_edgeSet.mpr h⟩
    obtain ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ := Sym2.eq_iff.mp (hLabel e)
    · have hq' : q b * g (label e) = q a := by simpa only [h₀,h₁] using hq e
      have hu' : u b * g (label e) = u a := by simpa only [h₀,h₁] using hu e
      exact mul_right_cancel (hq'.trans (ha.trans hu'.symm))
    · have hq' : q a * g (label e) = q b := by simpa only [h₀,h₁] using hq e
      have hu' : u a * g (label e) = u b := by simpa only [h₀,h₁] using hu e
      exact hq'.symm.trans ((congrArg (fun k => k * g (label e)) ha).trans hu')
  have hWalk {a b : Fin D.components} (p : T.Walk a b) : q a = u a → q b = u b := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hStep h ha)
  funext c
  obtain ⟨p⟩ := hT.1 root c
  exact hWalk p (hqRoot.trans huRoot.symm)

namespace ReferencePantsGraphFrames

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ} (F : ∀ t, ReferencePantsGraphFrames D (x t) Pᵥ (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (Rᵥ c).val), Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)

local notation "M" => C(X, PSL2)
local notation "V[" i ";" j "]" => D.edgeVertex (i,j)

/-- On the original labelled tree the continuous placement has the exact
given base placement and all routes evaluate to the identity at every length. -/
theorem exists_continuous_reference_length_placement_on_original_tree
    (T : SimpleGraph (Fin D.components)) (hT : T.IsTree)
    (label : T.edgeSet → Fin r) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (root : Fin D.components) (s : X) (u : Fin D.components → PSL2)
    (huRoot : u root = 1)
    (hu : ∀ e, u V[label e;1] * (F s).motion (label e) = u V[label e;0]) :
    ∃ q : Fin D.components → M,
      q root = 1 ∧ (∀ c, q c s = u c) ∧
      (∀ e t, q V[label e;1] t * (F t).motion (label e) = q V[label e;0] t) ∧
      ∀ a b, ∃ w : Word (continuousReferenceLengthAlgebra F hρ hF σ hσ q) a b, w.eval = 1 := by
  let motion (e : Fin r) : M := ⟨fun t => (F t).motion e,hF e⟩
  obtain ⟨q,hRoot,hTree⟩ := placement_on_original_labelled_tree D T hT label hLabel root motion
  have hEq (e : T.edgeSet) (t : X) :
      q V[label e;1] t * (F t).motion (label e) = q V[label e;0] t :=
    congrArg (fun p : M => p t) (hTree e)
  have hBase : (fun c => q c s) = u := placement_on_original_labelled_tree_unique D T hT label
    hLabel root (fun e => (F s).motion e) (congrArg (fun p : M => p s) hRoot) huRoot
    (fun e => hEq e s) hu
  refine ⟨q,hRoot,congrFun hBase,hEq,?_⟩
  apply actual_spanning_tree_identity_words_of_group D
    (continuousReferenceLengthAlgebra F hρ hF σ hσ q) (fun _ => rfl) (fun _ => rfl)
    T hT label hLabel
  intro e j
  apply ContinuousMap.ext
  intro t
  have hForward : (F t).forward (fun c => q c t) (label e) = 1 := by
    simp only [forward,hEq e t,mul_inv_cancel]
  fin_cases j
  · change ((F t).forward (fun c => q c t) (label e))⁻¹ = 1
    rw [hForward,inv_one]
  · exact hForward

end ReferencePantsGraphFrames

end WP.V5.Stage1.DisjointCarriers
