import Papers.WP.Proof.Analysis.Painleve.PainleveGermSeparation
import Papers.WP.Proof.Analysis.Painleve.PainleveGermInstances
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter Topology unitInterval
open scoped Topology

/-- Actual continuous continuations of a PI germ along the same connected
parameter family are unique once they agree at one starting point. -/
theorem lift_unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {F G : A → SolutionGerm} (hF : Continuous F) (hG : Continuous G)
    (hbase : point ∘ F = point ∘ G) (a : A) (ha : F a = G a) : F=G :=
  point_isSeparatedMap.eq_of_comp_eq point_isLocalHomeomorph.isLocallyInjective hF hG hbase a ha

/-- The abstract monodromy theorem now applies to the constructed actual PI germ
space. This is uniqueness for existing continuous lifts; existence of such lifts
along arbitrary paths remains a separate obligation. -/
theorem homotopy_lifts_same_endpoint {γ₀ γ₁ : C(I,ℂ)}
    (γ : γ₀.HomotopyRel γ₁ {0,1}) (Γ : I → C(I,SolutionGerm))
    (hbase : ∀ t s, point (Γ t s) = γ (t,s))
    (hstart : ∀ t, Γ t 0 = Γ 0 0) (t : I) : Γ t 1=Γ 0 1 :=
  point_isLocalHomeomorph.monodromy_theorem point_isSeparatedMap γ Γ hbase hstart t

end WP.Analysis.PainleveGerms.SolutionGerm
