import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAdaptedBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshJetVanishing

/-! Lifting prescribed columns for a free quotient of a graded piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

namespace Jets

variable {R A B W : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [AddCommGroup W] [Module R W]
    (U : Submodule R A) (V : Submodule R B) (i : A →ₐ[R] B) (l : B →ₗ[R] W)
    {r d : ℕ} (x : Fin r → A) (z : Fin d → W)

theorem lift_family (hi : Function.Injective i) (hm : ∀ a, a ∈ U → i a ∈ V)
    (kill : Kills U i l) (recover : Recovers U V i l) (cover : CoversJets V l)
    (hx : LinearIndependent R x) (hs : Submodule.span R (Set.range x) = U)
    (hz : LinearIndependent R z) (ht : Submodule.span R (Set.range z) = ⊤) :
    ∃ y : Fin (r + d) → B, LinearIndependent R y ∧ Submodule.span R (Set.range y) = V ∧
      (∀ j, y (Fin.castAdd d j) = i (x j)) ∧ (∀ j : Fin d, l (y (Fin.natAdd r j)) = z j) := by
  choose w hw he using fun j => cover (z j)
  let y (k : Fin (r + d)) : B := Fin.addCases (fun j => i (x j)) w k
  have hx' (j : Fin r) : x j ∈ U := hs ▸ Submodule.subset_span (Set.mem_range_self _)
  have old (j : Fin r) : y (Fin.castAdd d j) = i (x j) := by simp [y]
  have zero (j : Fin r) : l (y (Fin.castAdd d j)) = 0 := by
    rw [old]
    exact kill _ (hx' j)
  have new (j : Fin d) : l (y (Fin.natAdd r j)) = z j := by simp [y, he]
  have hy : ∀ j, y j ∈ V := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · rw [old]
      exact hm _ (hx' j)
    · simpa [y] using hw j
  exact ⟨y, extended_independent i l x y z old zero new hi hx hz,
    extended_span U V i l x y z old new hs ht hy recover, old, new⟩

end Jets

end WP.AlgebraicGeometry.MarkedCurves.Deligne
