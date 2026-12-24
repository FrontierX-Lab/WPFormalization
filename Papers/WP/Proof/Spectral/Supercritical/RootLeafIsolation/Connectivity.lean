import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarRecognition.Sides
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeOrientation

/-! Actual side inclusion from connected complements and retained original
edge incidence. No laminarity, ancestry or graph comparison is a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.RootLeafIsolation
open WP.External WP.RandomGeometry WP.Critical Finset
open scoped Classical
variable {n r:ℕ}(D:MulticurveCutData n r)

lemma side_mem_iff_along_avoiding (e:Fin r)(U V:Finset (Fin D.components))(hU:D.IsSide e U)
    (havoid:D.edgeVertex (e,0)∉V ∨ D.edgeVertex (e,1)∉V)
    {a b:Fin D.components}(hp:Relation.ReflTransGen (D.AdjacentWithin V) a b):
    (a∈U↔b∈U):=by
  induction hp with
  | refl=>exact Iff.rfl
  | @tail b c hp hadj ih=>
    obtain ⟨hb,hc,f,hf⟩:=hadj
    have hfe:f≠e:=by
      intro he
      subst f
      have hboth:D.edgeVertex (e,0)∈V ∧D.edgeVertex (e,1)∈V:=by
        rcases hf with ⟨h0,h1⟩|⟨h0,h1⟩
        · exact ⟨h0 ▸ hb,h1 ▸ hc⟩
        · exact ⟨h1 ▸ hc,h0 ▸ hb⟩
      exact havoid.elim (fun h=>h hboth.1) (fun h=>h hboth.2)
    have hh:=PlanarCut.side_mem_iff_of_ne D e f U hU hfe
    rcases hf with ⟨h0,h1⟩|⟨h0,h1⟩
    · exact ih.trans (by simpa only [h0,h1] using hh)
    · exact ih.trans (by simpa only [h0,h1] using hh.symm)

/-- If the original edge e lies wholly inside the other root-avoiding side,
its own root-avoiding side is contained there. Connected complement paths
supply the inclusion; no descendant-set field is used. -/
lemma side_subset_of_internal_edge (root:Fin D.components)(e f:Fin r)
    (U V:Finset (Fin D.components))(hU:D.IsSide e U)(hV:D.IsSide f V)
    (hrU:root∉U)(hrV:root∉V)(hi:e∈D.internalEdges V):U⊆V:=by
  have hboth:D.edgeVertex (e,0)∈V ∧D.edgeVertex (e,1)∈V:=(Finset.mem_filter.mp hi).2
  intro c hc
  by_contra hnot
  have hp:Relation.ReflTransGen (D.AdjacentWithin (univ\V)) root c:=
    hV.2.2.2.2.2 root (by simp [hrV]) c (by simp [hnot])
  have hh:=side_mem_iff_along_avoiding D e U (univ\V) hU (Or.inl (by simp [hboth.1])) hp
  exact hrU (hh.mpr hc)

lemma distinct_sides_ne (e f:Fin r)(U V:Finset (Fin D.components))
    (hU:D.IsSide e U)(hV:D.IsSide f V)(hef:e≠f):U≠V:=by
  intro he
  subst V
  have hh:({e}:Finset (Fin r))={f}:=hU.2.2.1.symm.trans hV.2.2.1
  exact hef (by simpa only [Finset.singleton_inj] using hh)

end WP.V5.Stage1.RootLeafIsolation
