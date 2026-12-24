import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineChamberTwistOrbit
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedFNFromCuffSection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness

/-! The genuine finite sequence of single-cuff twists accounts for every
marked difference between two representations with the same fine chambers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g) {L : Fin n → ℝ}

local notation "I" => Fin (pantsDimension g n)
local notation "Γ" => R.val
local notation "A" => E.axis
local notation "V" => Vertex Γ A
local notation "T" => dualGraph Γ A
local notation "C" i:max => original_singleton_cut_collapse Γ A i
local notation "X" => BorderedWP.MarkedClass P L
local notation "M" => BorderedWP.MarkedRepresentation P L

private def FineChamberCuffMatched {ρ σ : Representation R}
    (c : OriginalFineChamberConjugators E ρ σ) (i : I) : Prop :=
  ∀ x y : V, (T).Adj x y → (C i) x ≠ (C i) y → c.frame x = c.frame y

private theorem fine_all_cuffs_matched_conjugate {ρ σ : Representation R}
    (c : OriginalFineChamberConjugators E ρ σ) (hClean : ∀ i, FineChamberCuffMatched E c i) :
    RepresentationConjugate ρ σ := by
  have hA : IsSimpleCut Γ A := ⟨E.simple, E.disjoint⟩
  have hEdges (x y : V) (hxy : (T).Adj x y) : c.frame x = c.frame y := by
    obtain ⟨hne, W, hx, hy⟩ := hxy
    obtain ⟨i, d, hW⟩ := W.property
    have hCross := (original_singleton_cut_collapse_shared_wall Γ A i hA hne W hx hy i d hW).2 rfl
    exact hClean i x y ⟨hne, W, hx, hy⟩ hCross.1
  have hPath {x y : V} (p : (T).Walk x y) : c.frame x = c.frame y := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (hEdges _ _ h).trans ih
  have hConn := native_dualGraph_connected Γ A hA
  obtain ⟨v⟩ := hConn.nonempty
  refine ⟨(c.frame v)⁻¹, fun d => ?_⟩
  obtain ⟨p⟩ := hConn (d • v) v
  have he := hPath p
  rw [c.on_translate] at he
  calc
    σ.hom d = (σ.hom d * c.frame v * (ρ.hom d)⁻¹) * ρ.hom d * (c.frame v)⁻¹ := by group
    _ = _ := by rw [he, inv_inv]

private theorem fine_cuff_fold_agrees {Y : Type*} (F : I → Y × ℝ → Y)
    (is : List I) (x : Y) (t s : I → ℝ) (h : ∀ i ∈ is, t i = s i) :
    is.foldl (fun z i => F i (z, t i)) x = is.foldl (fun z i => F i (z, s i)) x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, h i List.mem_cons_self]
    exact ih (F i (x, s i)) (fun j hj => h j (List.mem_cons_of_mem i hj))

private theorem original_fine_match_list
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (F : I → X × ℝ → X)
    (hRead : ∀ i (ρ τ : M) t, BorderedWP.PhysicalTwistRelation E i ρ τ t →
      F i (BorderedWP.toMarkedClass ρ, t) = BorderedWP.toMarkedClass τ)
    (hMoves : ∀ (ρ : M) i t, ∃ τ : M, BorderedWP.PhysicalTwistRelation E i ρ τ t)
    (σ : M) (is : List I) (hnodup : is.Nodup) (ρ : M)
    (c : OriginalFineChamberConjugators E ρ.val σ.val)
    (done : Set I) (hDone : ∀ i ∈ done, FineChamberCuffMatched E c i) :
    ∃ (t : I → ℝ) (τ : M) (c' : OriginalFineChamberConjugators E τ.val σ.val),
      is.foldl (fun z i => F i (z, t i)) (BorderedWP.toMarkedClass ρ) = BorderedWP.toMarkedClass τ ∧
      ∀ j, (j ∈ done ∨ j ∈ is) → FineChamberCuffMatched E c' j := by
  classical
  induction is generalizing ρ done with
  | nil =>
    refine ⟨0, ρ, c, rfl, fun j hj => hDone j ?_⟩
    simpa only [List.not_mem_nil, or_false] using hj
  | cons i is ih =>
    obtain ⟨t, τ, c', hTw, hClean⟩ := original_fine_match_one_cuff E l ρ σ c i (hMoves ρ i)
    have hNew (j : I) (hj : j ∈ insert i done) : FineChamberCuffMatched E c' j := by
      intro x y hxy hC
      rcases Set.mem_insert_iff.mp hj with hj | hj
      · exact hClean j x y hxy hC (Or.inl hj)
      · exact hClean j x y hxy hC (Or.inr (hDone j hj x y hxy hC))
    have hnodup' := List.nodup_cons.mp hnodup
    obtain ⟨s, ξ, c'', hξ, hRest⟩ := ih hnodup'.2 τ c' (insert i done) hNew
    let u := Function.update s i t
    refine ⟨u, ξ, c'', ?_, fun j hj => hRest j ?_⟩
    · rw [List.foldl_cons, show u i = t from Function.update_self i t s, hRead i ρ τ t hTw]
      exact (fine_cuff_fold_agrees F is (BorderedWP.toMarkedClass τ) u s
        (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hnodup'.1) _ _)).trans hξ
    · rcases hj with hj | hj
      · exact Or.inl (Set.mem_insert_of_mem i hj)
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl (Set.mem_insert _ _)
        · exact Or.inr hj

/-- Exact fine-chamber rigidity suffices for transitivity of the original
physical cuff actions on the two actual marked representations. -/
theorem original_fine_chamber_twist_orbit
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (F : I → X × ℝ → X)
    (hRead : ∀ i (ρ τ : M) t, BorderedWP.PhysicalTwistRelation E i ρ τ t →
      F i (BorderedWP.toMarkedClass ρ, t) = BorderedWP.toMarkedClass τ)
    (hMoves : ∀ (ρ : M) i t, ∃ τ : M, BorderedWP.PhysicalTwistRelation E i ρ τ t)
    (ρ σ : M) (hRigidity : ∀ v : V, ∃! c : PSL2, ∀ d : Deck Γ, d • v = v →
        σ.val.hom d = c * ρ.val.hom d * c⁻¹) :
    ∃ t : I → ℝ, original_fixedCuffTwistWord F (BorderedWP.toMarkedClass ρ) t =
      BorderedWP.toMarkedClass σ := by
  obtain ⟨c⟩ := original_fine_chamber_conjugators_of_unique E ρ.val σ.val hRigidity
  obtain ⟨t, τ, c', hτ, hMatched⟩ := original_fine_match_list E l F hRead hMoves σ
    (List.finRange _) (List.nodup_finRange _) ρ c ∅ (fun _ h => (Set.notMem_empty _ h).elim)
  exact ⟨t, hτ.trans (Quot.sound (fine_all_cuffs_matched_conjugate E c'
    (fun i => hMatched i (Or.inr (List.mem_finRange i)))))⟩


/-- Equality in the original mixed marked quotient is literal PSL conjugacy. -/
theorem actual_mixed_marked_conjugate_of_class_eq (ρ τ : M)
    (h : BorderedWP.toMarkedClass ρ = BorderedWP.toMarkedClass τ) :
    RepresentationConjugate ρ.val τ.val := by
  let rel (a b : M) := RepresentationConjugate a.val b.val
  have hEquiv : Equivalence rel := by
    refine ⟨fun a => ⟨1,fun _ => by simp⟩,?_,?_⟩
    · rintro a b ⟨c,hc⟩
      refine ⟨c⁻¹,fun d => ?_⟩
      rw [hc d]
      group
    · rintro a b c ⟨u,hu⟩ ⟨v,hv⟩
      refine ⟨u*v,fun d => ?_⟩
      rw [hv d,hu d]
      group
  exact hEquiv.eqvGen_iff.mp (Quot.eqvGen_exact h)

/-- A single marked family with all real physical cuff parameters already
exhausts its length fibre. One only needs to realize the original twists
within this family, including when its chosen representatives are conjugate. -/
theorem original_fine_physical_twist_family_exhausts_length_fibre
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (family : (I → ℝ) → M) (σ : M)
    (hStep : ∀ (p : I → ℝ) (i : I) (t : ℝ), ∃ τ : M,
      BorderedWP.PhysicalTwistRelation E i (family p) τ t ∧
      BorderedWP.toMarkedClass τ = BorderedWP.toMarkedClass (family (Function.update p i (p i+t))))
    (hRigidity : ∀ v : V, ∃! c : PSL2, ∀ d : Deck Γ, d • v = v →
      σ.val.hom d = c * (family 0).val.hom d * c⁻¹) :
    ∃ p : I → ℝ, BorderedWP.toMarkedClass (family p) = BorderedWP.toMarkedClass σ := by
  classical
  have hMatch (is : List I) (p : I → ℝ) (c : OriginalFineChamberConjugators E (family p).val σ.val)
      (done : Set I) (hDone : ∀ i ∈ done, FineChamberCuffMatched E c i) :
      ∃ (q : I → ℝ) (cc : OriginalFineChamberConjugators E (family q).val σ.val),
        ∀ j, (j ∈ done ∨ j ∈ is) → FineChamberCuffMatched E cc j := by
    induction is generalizing p done with
    | nil =>
      refine ⟨p,c,fun j hj => hDone j ?_⟩
      simpa only [List.not_mem_nil,or_false] using hj
    | cons i is ih =>
      obtain ⟨t,τ,c',hTw,hClean⟩ := original_fine_match_one_cuff E l (family p) σ c i
        (fun s => (hStep p i s).imp fun _ h => h.1)
      let r := Function.update p i (p i+t)
      obtain ⟨η,hEta,hClass⟩ := hStep p i t
      have he : BorderedWP.toMarkedClass τ = BorderedWP.toMarkedClass (family r) :=
        (congrArg BorderedWP.toMarkedClass
          (original_bordered_physical_twist_unique i (family p) τ η t hTw hEta)).trans hClass
      obtain ⟨d,hd⟩ := actual_mixed_marked_conjugate_of_class_eq τ (family r) he
      let c'' : OriginalFineChamberConjugators E (family r).val σ.val := {
        frame := fun v => c'.frame v*d
        on_stabilizer := fun v b hb => by
          rw [hd b,c'.on_stabilizer v b hb]
          group
        on_translate := fun b v => by
          rw [hd b,c'.on_translate]
          group }
      have hNew (j : I) (hj : j ∈ insert i done) : FineChamberCuffMatched E c'' j := by
        intro x y hxy hC
        apply congrArg (fun z : PSL2 => z*d)
        rcases Set.mem_insert_iff.mp hj with hj | hj
        · exact hClean j x y hxy hC (Or.inl hj)
        · exact hClean j x y hxy hC (Or.inr (hDone j hj x y hxy hC))
      obtain ⟨q,cc,hRest⟩ := ih r c'' (insert i done) hNew
      refine ⟨q,cc,fun j hj => hRest j ?_⟩
      rcases hj with hj | hj
      · exact Or.inl (Set.mem_insert_of_mem i hj)
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl (Set.mem_insert _ _)
        · exact Or.inr hj
  obtain ⟨c⟩ := original_fine_chamber_conjugators_of_unique E (family 0).val σ.val hRigidity
  obtain ⟨p,c',hDone⟩ := hMatch (List.finRange _) 0 c ∅ (fun _ hj => (Set.notMem_empty _ hj).elim)
  exact ⟨p,Quot.sound (fine_all_cuffs_matched_conjugate E c'
    (fun j => hDone j (Or.inr (List.mem_finRange j))))⟩

end WP.V5.BoundaryRelabelProposal
