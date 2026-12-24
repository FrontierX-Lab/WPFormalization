import Papers.WP.Proof.V5.ShortCurves.Proofs.ConnectedCollar.Counting

noncomputable section
universe u v w z
namespace WP.V5.Stage1.ConnectedCollar
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open Set
open scoped Classical BigOperators

/-- Full original v5 public cusped tuple type, now proved through actual
sharp collar lifts and genuine finite crossing parameters. The common bound
is chosen before every genus, cusp count, metric and original tuple. -/
theorem cusped_tuple_intersection_bound_proof
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (r : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℕ, ∀ g n : ℕ, WP.Stable g n →
      ∀ X : G.Moduli g n (fun _ => 0), ∀ γ : Fin r → H.Primitive g n X,
      Function.Injective γ → (∀ i, H.simple (γ i)) →
      (∀ i, H.length (γ i) ≤ L) →
      (∀ i j : Fin r, i ≠ j →
        (((A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i))) ∩
          ((A.model g n X).curves.trace (A.primitiveEquiv g n X (γ j)))).Finite) ∧
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
        Nat.card {p : (A.model g n X).surface.Point //
          p ∈ (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i)) ∩
            (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ j))}) ≤ C := by
  let N := Nat.floor (L/Real.arsinh (1/Real.sinh (L/2)))+1
  refine ⟨r*(r*N),?_⟩
  intro g n _ X γ hγ hsimple hlength
  have hpair (i j : Fin r) (hne : i ≠ j) :
      (((A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i))) ∩
        ((A.model g n X).curves.trace (A.primitiveEquiv g n X (γ j)))).Finite ∧
      Nat.card {p : (A.model g n X).surface.Point //
        p ∈ (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i)) ∩
          (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ j))} ≤ N := by
    apply actual_trace_intersection_finite_card_bound (A.model g n X) (AC.complete_domain g n X)
      _ _ ((AC.simple_iff g n X (γ i)).mp (hsimple i))
      (fun he => hne (hγ ((A.primitiveEquiv g n X).injective he))) L hL
    · rw [A.length_eq]
      exact hlength i
    · rw [A.length_eq]
      exact hlength j
  refine ⟨fun i j hij => (hpair i j hij).1,?_⟩
  calc
    _ ≤ ∑ _i : Fin r, r*N := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin r => i < j), N := by
          apply Finset.sum_le_sum
          intro j hj
          exact (hpair i j (ne_of_lt (Finset.mem_filter.mp hj).2)).2
        _ ≤ ∑ _j : Fin r, N :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        _ = r*N := by simp
    _ = r*(r*N) := by simp

end WP.V5.Stage1.ConnectedCollar
