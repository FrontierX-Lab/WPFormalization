import Papers.WP.Proof.Local.WordLines.AmbientPaths

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.WordLines
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Local.FullSupportStabilizer WP.V5.Local.WordGraphBorel
open WP.V5.Local.DeckPathBorel WP.V5.Local.TupleAnnular WP.V5.Stage1
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.External.ShortSupportingPieceGeometry

/-- Some ACTUAL connected component of the original word graph fills the
SAME actual PSL convex core. No family observable is supplied as data. -/
def componentCoreFull (Gamma : SurfaceGroup) (W : Finset PSL2) : Prop :=
  ∃ x ∈ wordGraph Gamma W,
    closedGeodesicHull (connectedComponentIn (wordGraph Gamma W) x)=CoreCover.coreDomain Gamma.val.group

def seedCoreFull {j : ℕ} (Gamma : SurfaceGroup) (a : Fin j → PSL2) : Prop :=
  ∃ i : ShortWordIndex j, IsAxial (shortWordAt a i) ∧
    ∃ x ∈ axisSet (shortWordAt a i),
      closedGeodesicHull (connectedComponentIn (wordGraph Gamma (shortBasedWords a)) x)=
        CoreCover.coreDomain Gamma.val.group

theorem full_word_component_stabilizer (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (W : Finset PSL2) (D : WordRootFamily Gamma W) (x : ℍ) (hx : x ∈ wordGraph Gamma W)
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty)
    (hFull : closedGeodesicHull (connectedComponentIn (wordGraph Gamma W) x)=
      CoreCover.coreDomain Gamma.val.group) (g : Deck Gamma) :
    (fun z : ℍ => (g : PSL2) • z) '' connectedComponentIn (wordGraph Gamma W) x =
      connectedComponentIn (wordGraph Gamma W) x := by
  have hGraph := wordCatalogue_upstairs_eq Gamma l W D
  have hxN : x ∈ upstairsCut l.group (wordCatalogue Gamma l W D) := hGraph.symm ▸ hx
  have hFullN : closedGeodesicHull
      (connectedComponentIn (upstairsCut l.group (wordCatalogue Gamma l W D)) x)=
        CoreCover.coreDomain Gamma.val.group := hGraph.symm ▸ hFull
  have hS := (native_hull_eq_core_iff_full_stabilizer Gamma l (wordCatalogue Gamma l W D) x hxN hInt).mp hFullN
  let b := l.equivalence.symm g
  have he : (fun z : ℍ => (g : PSL2) • z)=(fun z : ℍ => (b : SL(2,ℝ)) • z) := by
    funext z
    rw [←CoherentLift.lift_action (Deck Gamma) l b]
    simp only [b,MulEquiv.apply_symm_apply]
  rw [he,←hGraph]
  exact hS b

/-- A component filling the whole core has the whole deck stabilizer, so a
translated seed can be moved back to its literal unshifted original word.
This is proved, not presumed from an individual conjugacy. -/
theorem componentCoreFull_iff_seedCoreFull {j : ℕ} (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (a : Fin j → PSL2)
    (D : WordRootFamily Gamma (shortBasedWords a))
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    componentCoreFull Gamma (shortBasedWords a) ↔ seedCoreFull Gamma a := by
  constructor
  · rintro ⟨x,hx,hFull⟩
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨g,y,hy,he⟩ := mem_iUnion.mp hw
    obtain ⟨i,hi⟩ := (mem_shortBasedWords_iff a w.val).mp (Finset.mem_filter.mp w.property).1
    have hS := full_word_component_stabilizer Gamma l (shortBasedWords a) D x hx hInt hFull g⁻¹
    have hmove : ((g⁻¹ : Deck Gamma) : PSL2) • x=y := by
      rw [←he]
      exact inv_smul_smul (g : PSL2) y
    have hyC : y ∈ connectedComponentIn (wordGraph Gamma (shortBasedWords a)) x :=
      hS.subset ⟨x,mem_connectedComponentIn hx,hmove⟩
    have hyFull : closedGeodesicHull
        (connectedComponentIn (wordGraph Gamma (shortBasedWords a)) y)=CoreCover.coreDomain Gamma.val.group := by
      rw [←connectedComponentIn_eq hyC]
      exact hFull
    exact ⟨i,hi.symm ▸ (Finset.mem_filter.mp w.property).2,y,hi.symm ▸ hy,hyFull⟩
  · rintro ⟨i,hi,x,hx,hFull⟩
    let w : axialWords (shortBasedWords a) := ⟨shortWordAt a i,
      Finset.mem_filter.mpr ⟨(mem_shortBasedWords_iff a _).mpr ⟨i,rfl⟩,hi⟩⟩
    exact ⟨x,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨1,x,hx,one_smul PSL2 x⟩⟩,hFull⟩

/-- Complete actual component-fullness to concrete Borel-path dictionary.
All finite tuple orders are retained; if there is no active word, both
existential statements are false. -/
theorem componentCoreFull_iff_wordAxisPaths {j : ℕ} (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (a : Fin j → PSL2)
    (D : WordRootFamily Gamma (shortBasedWords a))
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    componentCoreFull Gamma (shortBasedWords a) ↔
      ∃ i : ShortWordIndex j, IsAxial (shortWordAt a i) ∧
        ∀ g : PSL2, g ∈ Gamma.val.group →
          Relation.ReflTransGen (deckEdge Prod.fst (wordAxisEdge j) (Gamma,a)) (i,1) (i,g) := by
  rw [componentCoreFull_iff_seedCoreFull Gamma l a D hInt]
  constructor
  · rintro ⟨i,hi,x,hx,hFull⟩
    exact ⟨i,hi,(word_hull_eq_core_iff_all_wordAxisPaths Gamma l a D i hi hx hInt).mp hFull⟩
  · rintro ⟨i,hi,hpaths⟩
    obtain ⟨b,hb,P,hP,ht⟩ := hi
    have hx : b 0 ∈ axisSet (shortWordAt a i) := by
      rw [axisSet_eq_range _ b hb P hP ht]
      exact mem_range_self 0
    have hi : IsAxial (shortWordAt a i) := ⟨b,hb,P,hP,ht⟩
    exact ⟨i,hi,b 0,hx,(word_hull_eq_core_iff_all_wordAxisPaths Gamma l a D i hi hx hInt).mpr hpaths⟩

end WP.V5.Local.WordLines
