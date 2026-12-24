import Papers.WP.Proof.Local.WordLines.Chains

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WordLines
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Local.FullSupportStabilizer

/-- Transport the proved actual full-support test through ANY genuine
surjective line parameterization. Range equality and the deck action formula
are normal exact indexing facts, and are discharged for original word
indices in the concrete consumer. No injectivity or counting factor is used. -/
theorem word_hull_eq_core_iff_parameterChains {I : Type*}
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) (W : Finset PSL2)
    (D : WordRootFamily Gamma W) (f : I → Set ℍ)
    (hf : range f=range (wordLineAt Gamma W))
    (i : I) (target : Deck Gamma → I)
    (htarget : ∀ g, f (target g)=(fun z : ℍ => (g : PSL2) • z) '' f i)
    {x : ℍ} (hx : x ∈ f i)
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    WP.External.ShortSupportingPieceGeometry.closedGeodesicHull
        (connectedComponentIn (wordGraph Gamma W) x) = CoreCover.coreDomain Gamma.val.group ↔
      ∀ g : Deck Gamma, Relation.ReflTransGen
        (fun a b : I => (f a ∩ f b).Nonempty) i (target g) := by
  obtain ⟨j,hj⟩ := hf.subset (mem_range_self i)
  have hne : ∀ a, (f a).Nonempty := by
    intro a
    obtain ⟨b,hb⟩ := hf.subset (mem_range_self a)
    exact hb ▸ wordLineAt_nonempty Gamma W D b
  have hxj : x ∈ wordLineAt Gamma W j := hj.symm ▸ hx
  rw [word_hull_eq_core_iff_all_indexedChains Gamma l W D j hxj hInt]
  apply forall_congr'
  intro g
  have ht : f (target g)=wordLineAt Gamma W (j.1,g*j.2) := by
    rw [htarget,←hj,←wordLineAt_deck_mul]
  rw [←indexed_lineChain_iff (wordLineAt Gamma W) (wordLineAt_nonempty Gamma W D) j (j.1,g*j.2)]
  rw [←indexed_lineChain_iff f hne i (target g)]
  rw [hf,←hj,ht]

/-- Restricting actual edge paths to their genuine valid vertices neither
loses nor invents a path. The endpoints are literal subtype elements. -/
theorem reflTransGen_subtype_iff {X : Type*} (P : X → Prop) (r : X → X → Prop)
    (hr : ∀ a b, r a b → P a ∧ P b) (u v : {x // P x}) :
    Relation.ReflTransGen r u.val v.val ↔
      Relation.ReflTransGen (fun a b : {x // P x} => r a.val b.val) u v := by
  constructor
  · intro h
    have lift : ∀ a b, Relation.ReflTransGen r a b →
        ∀ aa bb : {x // P x}, aa.val=a → bb.val=b →
          Relation.ReflTransGen (fun c d : {x // P x} => r c.val d.val) aa bb := by
      intro a b hab
      induction hab with
      | refl =>
        intro aa bb ha hb
        have he : aa=bb := Subtype.ext (ha.trans hb.symm)
        subst bb
        exact .refl
      | @tail b c _hab hbc ih =>
        intro aa cc ha hc
        let bb : {x // P x} := ⟨b,(hr b c hbc).1⟩
        exact (ih aa bb ha rfl).tail (by simpa only [hc] using hbc)
    exact lift _ _ h u v rfl rfl
  · exact Relation.ReflTransGen.lift Subtype.val (fun _ _ h => h) u v

end WP.V5.Local.WordLines
