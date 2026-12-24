import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.DipoleReindex

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.CompetingCuts
open WP.External WP.Critical
universe u v w z

/-- Keeping one edge of a genuine two-side cut with at least two edges
reconnects the two sides along another edge. No loop or planar convention
is substituted for connectedness of the actual one-curve complement. -/
lemma twoSide_singleton_components {n r : ℕ} {D : MulticurveCutData n r}
    {E : MulticurveCutData n 1} (hD : TwoSide D) (hr : 2 ≤ r) (e : Fin r)
    (R : D.Gluing (singletonEdge e) E) : E.components=1 := by
  let j : Fin r := if e.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hje : j≠e := by
    intro he
    have hv := congrArg Fin.val he
    dsimp only [j] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  have hj : j ∉ Set.range (singletonEdge e) := by
    rintro ⟨a,ha⟩
    change e=j at ha
    exact hje ha.symm
  have hmap := R.deleted_same_vertex j hj
  have hall (c : Fin D.components) :
      R.vertexMap c=R.vertexMap (D.edgeVertex (j,0)) := by
    by_cases hc : c=D.edgeVertex (j,0)
    · exact congrArg R.vertexMap hc
    · have hc' : c=D.edgeVertex (j,1) :=
        other_vertex_unique hD.1 _ _ _ (Ne.symm hc) (hD.2 j)
      rw [hc']
      exact hmap.symm
  have he : Fintype.card (Fin E.components)=1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨R.vertexMap (D.edgeVertex (j,0)),?_⟩
    intro c
    obtain ⟨a,rfl⟩ := R.vertex_surjective c
    exact hall a
  simpa only [Fintype.card_fin] using he

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (RG : MulticurveRestrictionGeometry G H T)

include RG in
/-- EVERY physical curve of an original multi-edge common two-side boundary
is nonseparating in the original surface, by actual cut functoriality. -/
theorem twoSide_curve_nonseparating {g n r : ℕ} (o : T.Orbit g n r)
    (hD : TwoSide (T.cut o)) (hr : 2 ≤ r) (X : G.Moduli g n (fun _ => 0))
    (f : Fin r → H.Primitive g n X) (hf : T.orbitMem o X f) (e : Fin r) :
    IsNonseparating T (f e) := by
  have hm := RG.orbitMem_restrict (singletonEdge e) o X f hf
  obtain ⟨R⟩ := RG.cut_restrict (singletonEdge e) o
  apply (isNonseparating_iff_components T (RG.restrictOrbit (singletonEdge e) o) (f e) hm).mpr
  exact twoSide_singleton_components hD hr e R

end WP.V5.CompetingCuts
