import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionCoarseChamber
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus

/-! The actual coarse cut of the cofinite sewing removes precisely
the auxiliary pants from the single component made of original pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Function WP.External
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

private def omitsSeamStep {n r k : ℕ} (D : MulticurveCutData n r) (i : Fin k ↪ Fin r)
    (v w : Fin D.components) : Prop :=
  ∃ a : Fin r, a ∉ range i ∧ ∃ b c : Fin 2, D.edgeVertex (a,b) = v ∧ D.edgeVertex (a,c) = w

private theorem original_omitsSeamStep_map {n r k : ℕ} {D E : MulticurveCutData n r}
    (J : D.Isomorphism E) (i : Fin k ↪ Fin r) {v w : Fin D.components}
    (h : omitsSeamStep D i v w) :
    omitsSeamStep E i (J.vertexEquiv v) (J.vertexEquiv w) := by
  obtain ⟨a,ha,b,c,rfl,rfl⟩ := h
  exact ⟨a,ha,(if J.flip a then b.rev else b),(if J.flip a then c.rev else c),
    (J.edge_eq a b).symm,(J.edge_eq a c).symm⟩

private theorem original_omitsSeamStep_unmap {n r k : ℕ} {D E : MulticurveCutData n r}
    (J : D.Isomorphism E) (i : Fin k ↪ Fin r) {v w : Fin E.components}
    (h : omitsSeamStep E i v w) :
    omitsSeamStep D i (J.vertexEquiv.symm v) (J.vertexEquiv.symm w) := by
  obtain ⟨a,ha,b,c,rfl,rfl⟩ := h
  let s (u : Fin 2) := if J.flip a then u.rev else u
  have hs (u : Fin 2) : s (s u) = u := by
    by_cases h : J.flip a
    · simp [s,h]
    · simp [s,h]
  have hu (u : Fin 2) : D.edgeVertex (a,s u) = J.vertexEquiv.symm (E.edgeVertex (a,u)) := by
    apply J.vertexEquiv.injective
    rw [J.vertexEquiv.apply_symm_apply,J.edge_eq]
    exact congrArg (fun b => E.edgeVertex (a,b)) (hs u)
  exact ⟨a,ha,s b,s c,hu b,hu c⟩

private theorem original_omitsSeamStep_path {n r k : ℕ} {D E : MulticurveCutData n r}
    (J : D.Isomorphism E) (i : Fin k ↪ Fin r) (v w : Fin D.components) :
    Relation.ReflTransGen (omitsSeamStep E i) (J.vertexEquiv v) (J.vertexEquiv w) ↔
      Relation.ReflTransGen (omitsSeamStep D i) v w := by
  constructor
  · intro h
    have hu {a b : Fin E.components} (h' : Relation.ReflTransGen (omitsSeamStep E i) a b) :
        Relation.ReflTransGen (omitsSeamStep D i) (J.vertexEquiv.symm a) (J.vertexEquiv.symm b) := by
      induction h' with
      | refl => exact .refl
      | tail _ hStep ih => exact .tail ih (original_omitsSeamStep_unmap J i hStep)
    simpa only [J.vertexEquiv.symm_apply_apply] using hu h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hStep ih => exact .tail ih (original_omitsSeamStep_map J i hStep)

variable {a k r : ℕ} (D : MulticurveCutData (a+k) r)
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (κ : Fin (r+k) → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin (a+(k+k)) ≃ ParabolicCuspClass Δ)

local notation "C" => mixedChamberCofiniteCompletion D
local notation "M" => cutData Δ κ hi hs hd hf β
local notation "I" => mixedCompletionKeepWaists r k
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β I
local notation "old" => Fin.castAdd k
local notation "added" => Fin.natAdd D.components

/-- Every original sewn piece lies in the same actual coarse chamber
when the only retained cuts are the added waists. The rest of the
actual coarse cut consists precisely of the individually attached pants. -/
theorem native_mixed_completion_coarse_chambers
    (hD : D.ConnectedWithin Finset.univ) (J : (C).Isomorphism M) :
    (∀ (c : Fin D.components) (v : Fin (C).components),
      parent (J.vertexEquiv (old c)) = parent (J.vertexEquiv v) ↔
        v ∈ range (old : Fin D.components → _)) ∧
    ∀ (i : Fin k) (v : Fin (C).components),
      parent (J.vertexEquiv (added i)) = parent (J.vertexEquiv v) ↔ v = added i := by
  have hParents (v w : Fin (C).components) :
      parent (J.vertexEquiv v) = parent (J.vertexEquiv w) ↔
        Relation.ReflTransGen (mixedCompletionOmittedStep D) v w :=
    (native_ordered_coarse_parent_eq_iff Δ κ hi hs hd hf β I _ _).trans
      (original_omitsSeamStep_path J I v w)
  exact ⟨fun c v => (hParents (old c) v).trans (mixed_completion_original_coarse_component D hD c v),
    fun i v => (hParents (added i) v).trans (mixed_completion_added_coarse_component D i v)⟩

#print axioms native_mixed_completion_coarse_chambers

end WP.V5.BoundaryRelabelProposal
