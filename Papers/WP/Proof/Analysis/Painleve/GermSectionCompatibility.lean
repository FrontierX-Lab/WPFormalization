import Papers.WP.Proof.Analysis.Painleve.DiskSectionPaths
import Papers.WP.Proof.Analysis.Painleve.PainleveGermLifting

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- Two actual solution-germ sections agreeing at one point agree on their
entire preconnected overlap, including any genuine pole germs in that overlap. -/
theorem sections_eq_on_preconnected_overlap {U V : Set ℂ}
    (F : C(U,SolutionGerm)) (G : C(V,SolutionGerm))
    (hF : ∀ z, (F z).point=(z : ℂ)) (hG : ∀ z, (G z).point=(z : ℂ))
    (hconn : IsPreconnected (U∩V)) {p : ℂ} (hp : p∈U∩V)
    (heq : F ⟨p,hp.1⟩=G ⟨p,hp.2⟩) :
    ∀ z : ↥(U∩V), F ⟨z,z.2.1⟩=G ⟨z,z.2.2⟩ := by
  let : PreconnectedSpace ↥(U∩V) := isPreconnected_iff_preconnectedSpace.mp hconn
  let f : ↥(U∩V) → SolutionGerm := fun z => F ⟨z,z.2.1⟩
  let g : ↥(U∩V) → SolutionGerm := fun z => G ⟨z,z.2.2⟩
  have hf : Continuous f := F.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hg : Continuous g := G.continuous.comp (continuous_subtype_val.subtype_mk _)
  have he : f=g := lift_unique hf hg (by funext z; exact (hF ⟨z,z.2.1⟩).trans (hG ⟨z,z.2.2⟩).symm) ⟨p,hp⟩ heq
  exact fun z => congrFun he z

/-- A genuine section agrees with an actual lift throughout a connected
parameter domain once they agree at one parameter. -/
theorem section_eq_existing_lift {X : Type*} [TopologicalSpace X] {S : Set X}
    {U : Set ℂ} (F : C(U,SolutionGerm)) (g : SolutionGerm)
    (hpoint : ∀ z, (F z).point=(z : ℂ))
    {Γ : X → SolutionGerm} {γ : X → ℂ} (hS : IsPreconnected S)
    (hΓ : ContinuousOn Γ S) (hγ : ContinuousOn γ S) (hmap : MapsTo γ S U)
    (hbase : ∀ t∈S, (Γ t).point=γ t) {t₀ : X} (ht₀ : t₀∈S)
    (hinit : Γ t₀=F ⟨γ t₀,hmap ht₀⟩) :
    ∀ t∈S, Γ t=totalSection F g (γ t) := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let f : S → SolutionGerm := fun t => Γ t
  let k : S → SolutionGerm := fun t => F ⟨γ t,hmap t.2⟩
  have hf : Continuous f := hΓ.domRestrict
  have hk : Continuous k := F.continuous.comp (hγ.domRestrict.subtype_mk _)
  have he : f=k := lift_unique hf hk (by funext t; exact (hbase t t.2).trans (hpoint ⟨γ t,hmap t.2⟩).symm)
    ⟨t₀,ht₀⟩ hinit
  intro t ht
  rw [totalSection_eq F g (hmap ht)]
  exact congrFun he ⟨t,ht⟩

end WP.Analysis.PainleveGerms.SolutionGerm
