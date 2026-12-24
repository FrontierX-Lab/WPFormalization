import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceLengthRegluing
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! The same original cuff word has its prescribed length throughout the
actual sewn family, including signed conjugate uses of its based word. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)
open WP.V5.Local.CutTree GraphSeam
open WP.Geometry.HyperbolicModel.Axial

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ} (F : ∀ t, ReferencePantsGraphFrames D (x t) Pᵥ (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (Rᵥ c).val), Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2)) (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (continuousReferenceLengthAlgebra F hρ hF σ hσ q) a b, w.eval = 1)

local notation "Q[" t "]" => (fun c => q c t)
local notation "J[" t "]" => (F t).nativeAlgebra Q[t]
local notation "E[" s ";" t "]" => referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t
local notation "V[" i "]" => D.edgeVertex (i, 1)
local notation "U[" t ";" i "]" =>
  q V[i] t * prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i 1 * (q V[i] t)⁻¹

/-- The original unsigned waist word with its exact placed vertex frame. -/
def movingReferenceCuff (t : X) (i : Fin r) : generated J[t] :=
  vertexInGenerated (A := J[t]) V[i]
    ⟨U[t;i],⟨_,⟨(Pᵥ V[i]).generator (prescribedCuffSlot D i 1),rfl⟩,rfl⟩⟩

/-- Evaluation between actual parents preserves the named cuff word. -/
theorem referenceLengthGraphBetween_moving_cuff (s t : X) (i : Fin r) :
    E[s;t] (movingReferenceCuff F q s i) = movingReferenceCuff F q t i := by
  apply Subtype.ext
  exact referenceLengthGraphBetween_vertex F hρ hF σ hσ q root hPaths s t V[i]
    ((Pᵥ V[i]).generator (prescribedCuffSlot D i 1))

/-- The moving original waist has the specified positive physical length. -/
theorem physicalLength_movingReferenceCuff (t : X) (i : Fin r) :
    physicalLength ((movingReferenceCuff F q t i).val) = (x t).val i := by
  let j := prescribedCuffSlot D i 1
  have hLen : 0 < D.boundaryLengths (x t).val V[i] j := by
    change 0 < D.boundaryLengths (x t).val V[i] (prescribedCuffSlot D i 1)
    rw [prescribedCuffSlot_length]
    exact (x t).property i
  change physicalLength U[t;i] = _
  rw [physicalLength_conjugate]
  exact ((ρ t V[i]).property.boundary_length j hLen).trans (prescribedCuffSlot_length D (x t) i 1)

/-- A based original cuff given by either signed conjugate of the marked
waist has its prescribed length at every parameter of the same graph. -/
theorem physicalLength_referenceLengthGraphBetween_of_cuff (s t : X) (i : Fin r)
    (a d : generated J[s])
    (h : a = d * movingReferenceCuff F q s i * d⁻¹ ∨
      a = d * (movingReferenceCuff F q s i)⁻¹ * d⁻¹) :
    physicalLength ((E[s;t] a).val) = (x t).val i := by
  rcases h with rfl | rfl
  · rw [map_mul,map_mul,map_inv,referenceLengthGraphBetween_moving_cuff]
    change physicalLength
      ((E[s;t] d).val * (movingReferenceCuff F q t i).val * (E[s;t] d).val⁻¹) = _
    rw [physicalLength_conjugate,physicalLength_movingReferenceCuff]
  · rw [map_mul,map_mul,map_inv,map_inv,referenceLengthGraphBetween_moving_cuff]
    change physicalLength
      ((E[s;t] d).val * (movingReferenceCuff F q t i).val⁻¹ * (E[s;t] d).val⁻¹) = _
    rw [physicalLength_conjugate,physicalLength_inv,physicalLength_movingReferenceCuff]

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
