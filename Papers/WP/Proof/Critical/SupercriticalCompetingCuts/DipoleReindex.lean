import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Permutation

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.CompetingCuts
open WP.External WP.Critical
universe u v w z

lemma other_vertex_unique {k : ℕ} (hk : k=2) (a b c : Fin k)
    (hab : a≠b) (hac : a≠c) : b=c := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hnab : a.val≠b.val := fun h => hab (Fin.ext h)
  have hnac : a.val≠c.val := fun h => hac (Fin.ext h)
  omega

/-- For a two-sided boundary graph every labelled edge has the same two
endpoints. Reordering edges changes only their allowed orientation flips,
not the actual component/genus/cusp-labelled cut class. -/
def full_reindex_twoSide_isomorphism {n r : ℕ} {D E : MulticurveCutData n r}
    (e : Equiv.Perm (Fin r)) (R : D.Gluing e.toEmbedding E) (hD : TwoSide D) :
    D.Isomorphism E := by
  let V : Fin D.components ≃ Fin E.components :=
    Equiv.ofBijective R.vertexMap (full_reindex_vertices_bijective e R)
  have hE := full_reindex_twoSide e R hD
  have hf (j : Fin r) : ∃ b : Bool, ∀ s : Fin 2,
      V (D.edgeVertex (j,s))=E.edgeVertex (j,if b then s.rev else s) := by
    have ha : V (D.edgeVertex (j,0))≠V (D.edgeVertex (j,1)) :=
      V.injective.ne (hD.2 j)
    have hb := hE.2 j
    by_cases h : V (D.edgeVertex (j,0))=E.edgeVertex (j,0)
    · refine ⟨false,?_⟩
      intro s
      fin_cases s
      · exact h
      · exact other_vertex_unique hE.1 _ _ _ ha (h ▸ hb)
    · have h0 : V (D.edgeVertex (j,0))=E.edgeVertex (j,1) :=
        other_vertex_unique hE.1 _ _ _ (Ne.symm h) hb
      have h1 : V (D.edgeVertex (j,1))=E.edgeVertex (j,0) :=
        other_vertex_unique hE.1 _ _ _ ha h
      refine ⟨true,?_⟩
      intro s
      fin_cases s
      · exact h0
      · exact h1
  exact { vertexEquiv:=V
          flip:=fun j => Classical.choose (hf j)
          genus_eq:=full_reindex_genus e R
          cusp_eq:=fun j => (R.cusp_eq j).symm
          edge_eq:=fun j => Classical.choose_spec (hf j) }

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (RG : MulticurveRestrictionGeometry G H T)

/-- SAME actual original cut orbit, not a guessed statistical symmetry. -/
theorem twoSide_restrictOrbit_eq {g n r : ℕ} (o : T.Orbit g n r)
    (hD : TwoSide (T.cut o)) (e : Equiv.Perm (Fin r)) :
    RG.restrictOrbit e.toEmbedding o=o := by
  obtain ⟨R⟩ := RG.cut_restrict e.toEmbedding o
  exact (T.cut_classifies o (RG.restrictOrbit e.toEmbedding o)
    ⟨full_reindex_twoSide_isomorphism e R hD⟩).symm

include RG in
/-- Every ordering of the SAME physical two-sided boundary is still in the
SAME cut orbit. This supplies the permutation hypothesis for the genuine
unordered 1/r! count, without putting it into a new geometry field. -/
theorem twoSide_orbitMem_permutation {g n r : ℕ} (o : T.Orbit g n r)
    (hD : TwoSide (T.cut o)) (X : G.Moduli g n (fun _ => 0))
    (f : Fin r → H.Primitive g n X) (hf : T.orbitMem o X f)
    (e : Equiv.Perm (Fin r)) : T.orbitMem o X (fun i => f (e i)) := by
  have hm := RG.orbitMem_restrict e.toEmbedding o X f hf
  change T.orbitMem (RG.restrictOrbit e.toEmbedding o) X (fun i => f (e i)) at hm
  rw [twoSide_restrictOrbit_eq T RG o hD e] at hm
  exact hm

end WP.V5.CompetingCuts
