import Papers.WP.Proof.Combinatorics.RootedClasses.Classes

/-! Own transport of the source edge-labelled rigidity to the ACTUAL cut.
All edge labels stay fixed. Loops may still reverse their two sides. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open scoped Classical BigOperators
universe u v w z
namespace WP.V5.DecoratedRootedSymmetry
open WP.External WP.Critical WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus WP.V5.Stage1.CarrierCut
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (K : CutSkeleton r q) (hK : K.Connected)
  (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
  (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
  (o : RootedOrbits T K U h (g:=g) (n:=n))
include hK hU hlarge

/-- The unchanged source threshold fixes the vertex action on the ACTUAL
T.cut o, through its genuine selected realization. No preferred exterior
ordering, topology bound or assumed rigidity conclusion is added. -/
theorem actual_cut_vertices_fixed (a : (T.cut o.val).Isomorphism (T.cut o.val)) :
    ∀ c, a.vertexEquiv c=c := by
  let i := selectedIsomorphism T K U h o
  let b := i.symm.trans (a.trans i)
  have hv := source_root_vertices_fixed K hK U hU h
    (selectedGenus T K U h o) (selectedGenus T K U h o)
    (selectedRealization_roots T K U h o) (selectedRealization_roots T K U h o)
    (realization_euler T K o.val (selectedRealization T K U h o)) hlarge
    (selectedCusps T K U h o) (selectedCusps T K U h o) b
  intro c
  apply i.vertexEquiv.injective
  have hc := hv (i.vertexEquiv c)
  change i.vertexEquiv (a.vertexEquiv (i.vertexEquiv.symm (i.vertexEquiv c))) = i.vertexEquiv c at hc
  simpa only [Equiv.symm_apply_apply] using hc

/-- Only NONLOOP edges are forced to have trivial flip. A loop flip is not
removed by vertex rigidity. -/
theorem actual_cut_flip_true_is_loop
    (a : (T.cut o.val).Isomorphism (T.cut o.val)) (e : Fin r) (he : a.flip e=true) :
    (T.cut o.val).edgeVertex (e,0)=(T.cut o.val).edgeVertex (e,1) := by
  have hfix := actual_cut_vertices_fixed T K hK U hU h hlarge o a
  have hside := a.edge_eq e 0
  rw [hfix] at hside
  simpa [he] using hside

theorem actual_cut_nonloop_flip_false
    (a : (T.cut o.val).Isomorphism (T.cut o.val)) (e : Fin r)
    (he : (T.cut o.val).edgeVertex (e,0)≠(T.cut o.val).edgeVertex (e,1)) :
    a.flip e=false := by
  cases hf : a.flip e with
  | false => rfl
  | true => exact False.elim (he (actual_cut_flip_true_is_loop T K hK U hU h hlarge o a e hf))

/-- Actual finite ambiguity is characterized, rather than discarded: every
allowed side flip is supported on loops, and every such loop flip is allowed. -/
theorem actual_cut_flipPreserves_iff (b : Fin r → Bool) :
    (T.cut o.val).FlipPreserves b ↔
      ∀ e, b e=true → (T.cut o.val).edgeVertex (e,0)=(T.cut o.val).edgeVertex (e,1) := by
  constructor
  · rintro ⟨v,hg,hc,hedge⟩ e he
    let a : (T.cut o.val).Isomorphism (T.cut o.val) :=
      ⟨v,b,hg,hc,hedge⟩
    exact actual_cut_flip_true_is_loop T K hK U hU h hlarge o a e he
  · intro hb
    refine ⟨Equiv.refl _,?_,?_,?_⟩
    · intro c; rfl
    · intro j; rfl
    · intro e j
      cases he : b e with
      | false => simp
      | true =>
        have hl := hb e he
        fin_cases j
        · simpa using hl
        · simpa using hl.symm

end WP.V5.DecoratedRootedSymmetry
