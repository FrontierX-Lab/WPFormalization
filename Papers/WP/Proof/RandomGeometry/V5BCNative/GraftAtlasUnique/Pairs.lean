import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Transition
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftRealizationProposal.Objects

/-! Equality of normalized actual graft charts propagates through every
finite-cost literal raw link. Leaf folding never identifies distinct charts. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Brownian.BC.GraftAtlasUnique
open MeasureTheory Set Common VertexRoot RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local GraftRealizationProposal SideDevelopment

theorem graft_chart_step {g : GraftedData} (D : GraftDevelopingAtlas g)
    (v w : GraftVertex g) (j k : Fin 3) (h : graftPaired g v j w k) :
    D.chart w = D.chart v * developingStep j k (graftCentre g v j+graftCentre g w k) := by
  have he : D.chart v = D.chart w * seamMap j k (graftCentre g v j+graftCentre g w k) := by
    apply psl_eq_of_agree_two _ _ (sidePoint j 0) (sidePoint j 1)
      (fun he => zero_ne_one (sidePoint_injective j he))
    · rw [mul_smul,seamMap_smul]
      exact D.edge_match v w j k 0 h
    · rw [mul_smul,seamMap_smul]
      exact D.edge_match v w j k 1 h
  rw [he,developingStep]
  group

theorem chart_equal_of_paired {g : GraftedData} (D E : GraftDevelopingAtlas g)
    (v w : GraftVertex g) (j k : Fin 3) (h : graftPaired g v j w k)
    (he : D.chart v=E.chart v) : D.chart w=E.chart w := by
  rw [graft_chart_step D v w j k h,graft_chart_step E v w j k h,he]

theorem chart_equal_of_finite_link {g : GraftedData} (D E : GraftDevelopingAtlas g)
    (x y : GraftRawPoint g) (hfinite : graftedLinkCost g x y ≠ ⊤)
    (he : D.chart x.1=E.chart x.1) : D.chart y.1=E.chart y.1 := by
  classical
  by_cases hg : graftedGluePair g x y ∨ graftedGluePair g y x
  · rcases (symmetric_graft_glue_iff g x y).mp hg with ht | hf | hf
    · obtain ⟨v,w,j,k,t,hp,rfl,rfl⟩ := ht
      exact chart_equal_of_paired D E v w j k hp he
    · obtain ⟨v,t,hv,rfl,rfl⟩ := hf
      exact he
    · obtain ⟨v,t,hv,rfl,rfl⟩ := hf
      exact he
  · have hxy : x.1=y.1 := by
      by_contra hne
      exact hfinite (by simp only [graftedLinkCost,ite_eq_right hg,ite_eq_right hne])
    simpa only [←hxy] using he

end WP.V5.Brownian.BC.GraftAtlasUnique
