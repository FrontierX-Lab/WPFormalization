import Papers.WP.Proof.Geometry.ActualDartMetric.PrimitiveDarts
import Papers.WP.Proof.Geometry.CarrierMonodromy.Components

noncomputable section
set_option autoImplicit false
universe u
open Set
open scoped UpperHalfPlane
namespace WP.V5.Stage1.DartMetric
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint

/-- On the ACTUAL original complete source, any two continuous lifts on
the same interval differ by ONE actual source deck transformation. No claim
is made about a partial core projection outside its lift domain. -/
theorem continuous_lifts_one_source_deck (S : QuotientSurface.{u})
    (hc : S.domain=univ) (l : SL2Lift (sourceDeck S))
    (f g : unitInterval → ℍ) (hf : Continuous f) (hg : Continuous g)
    (hproj : ∀ t,S.project (f t)=S.project (g t)) :
    ∃ b : S.Γ,∀ t,g t=b.val (f t) := by
  have hm (z : ℍ) : z∈S.domain := by rw [hc];trivial
  obtain ⟨b,hb⟩:=(S.fibers (f 0) (hm _) (g 0) (hm _)).mp (hproj 0)
  have hd (t : unitInterval) : S.project (b.val (f t))=S.project (f t) := by
    apply (S.fibers _ (hm _) _ (hm _)).mpr
    refine ⟨b⁻¹,?_⟩
    change b.val.symm (b.val (f t))=f t
    exact b.val.symm_apply_apply _
  have he : S.project ∘ (fun t => b.val (f t))=S.project ∘ g :=
    funext (fun t=>(hd t).trans (hproj t))
  have hh:=(CarrierComponents.source_projection_covering S hc l).eq_of_comp_eq
    (b.val.continuous.comp hf) hg he (0 : unitInterval) hb
  exact ⟨b,fun t=>(congrFun hh t).symm⟩

end WP.V5.Stage1.DartMetric
