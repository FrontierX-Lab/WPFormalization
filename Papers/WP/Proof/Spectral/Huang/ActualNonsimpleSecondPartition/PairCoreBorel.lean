import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairTrace
import Papers.WP.Proof.Local.WordLines.FullBorel
import Papers.WP.Proof.Local.SupportFibreConjugacy.Components

/-! Full support of the literal finite collection of actual axes. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordLines WP.V5.Local.WordMinimum WP.V5.Local.DeckPathBorel
open WP.V5.Local.AxisIntersection WP.V5.Local.FullWordCut
open WP.V5.Local.WordGraphBorel WP.V5.Local.SupportFibreConjugacy
open WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Stage1
open scoped UpperHalfPlane MatrixGroups

/-- The given axes alone, without adding any pair products. -/
def exactAxisWords {j : ℕ} (a : Fin j → PSL2) : Finset PSL2 := by
  classical
  exact Finset.univ.image a

private def exactAxisEdge {j : ℕ} (a : Fin j → PSL2)
    (u v : Fin j × PSL2) : Prop :=
  (axisSet (u.2*a u.1*u.2⁻¹) ∩ axisSet (v.2*a v.1*v.2⁻¹)).Nonempty

private def exactAxisLine {j : ℕ} (Γ : SurfaceGroup) (a : Fin j → PSL2)
    (v : Fin j × Deck Γ) : Set ℍ :=
  axisSet ((v.2:PSL2)*a v.1*(v.2:PSL2)⁻¹)

private theorem exactAxisLine_range {j : ℕ} (Γ : SurfaceGroup) (a : Fin j → PSL2)
    (hAx : ∀ i, IsAxial (a i)) :
    range (exactAxisLine Γ a) = range (wordLineAt Γ (exactAxisWords a)) := by
  classical
  ext L
  constructor
  · rintro ⟨⟨i,g⟩,rfl⟩
    let w : axialWords (exactAxisWords a) := ⟨a i,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem a (Finset.mem_univ i),hAx i⟩⟩
    exact ⟨(w,g),(axisSet_conjugate (a i) (g:PSL2)).symm⟩
  · rintro ⟨⟨w,g⟩,rfl⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp w.property).1
    refine ⟨(i,g),?_⟩
    change axisSet ((g:PSL2)*a i*(g:PSL2)⁻¹) = _
    rw [hi]
    exact axisSet_conjugate w.val (g:PSL2)

private theorem exactPaths_iff_ambient {j : ℕ} (Γ : SurfaceGroup) (a : Fin j → PSL2)
    (i : Fin j) :
    (∀ g : Deck Γ, Relation.ReflTransGen
      (fun u v : Fin j × Deck Γ => (exactAxisLine Γ a u ∩ exactAxisLine Γ a v).Nonempty)
      (i,1) (i,g)) ↔
    ∀ g : PSL2, g ∈ Γ.val.group →
      Relation.ReflTransGen (deckEdge Prod.fst (fun p => exactAxisEdge p.2) (Γ,a)) (i,1) (i,g) := by
  let P (v : Fin j × PSL2) : Prop := v.2 ∈ Γ.val.group
  let r := deckEdge Prod.fst (fun p : SurfaceGroup × (Fin j → PSL2) => exactAxisEdge p.2) (Γ,a)
  let e (v : Fin j × Deck Γ) : {v // P v} := ⟨(v.1,v.2.val),v.2.property⟩
  let d (v : {v // P v}) : Fin j × Deck Γ := (v.val.1,⟨v.val.2,v.property⟩)
  have hvalid : ∀ u v, r u v → P u ∧ P v := fun _ _ h => ⟨h.1,h.2.1⟩
  constructor
  · intro h g hg
    have hp : Relation.ReflTransGen (fun u v : {v // P v} => r u.val v.val)
        (e (i,1)) (e (i,⟨g,hg⟩)) := by
      apply Relation.ReflTransGen.lift e _ _ _ (h ⟨g,hg⟩)
      intro u v huv
      exact ⟨u.2.property,v.2.property,huv⟩
    exact (reflTransGen_subtype_iff P r hvalid (e (i,1)) (e (i,⟨g,hg⟩))).mpr hp
  · intro h g
    have hp := (reflTransGen_subtype_iff P r hvalid (e (i,1)) (e (i,g))).mp (h g.val g.property)
    exact Relation.ReflTransGen.lift d (fun u v hu => show
      (exactAxisLine Γ a (d u) ∩ exactAxisLine Γ a (d v)).Nonempty from hu.2.2) _ _ hp

private theorem exactCoreFull_iff_paths {j : ℕ} (Γ : SurfaceGroup) (a : Fin j → PSL2)
    (hMem : ∀ i, a i ∈ Γ.val.group) (hAx : ∀ i, IsAxial (a i))
    (hInt : (interior (CoreCover.coreDomain Γ.val.group)).Nonempty) :
    componentCoreFull Γ (exactAxisWords a) ↔
      ∃ i : Fin j, ∀ g : PSL2, g ∈ Γ.val.group →
        Relation.ReflTransGen (deckEdge Prod.fst (fun p => exactAxisEdge p.2) (Γ,a))
          (i,1) (i,g) := by
  classical
  let W := exactAxisWords a
  let l := CoherentLift.classicalLift (Deck Γ) Γ.property.2
  have hW : ∀ w ∈ W, w ∈ Γ.val.group := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact hMem i
  obtain ⟨D⟩ := exists_wordRootFamily Γ W hW
  have hCriterion (i : Fin j) (x : ℍ) (hx : x ∈ axisSet (a i)) :
      closedGeodesicHull (connectedComponentIn (wordGraph Γ W) x) =
        CoreCover.coreDomain Γ.val.group ↔
        ∀ g : PSL2, g ∈ Γ.val.group →
          Relation.ReflTransGen (deckEdge Prod.fst (fun p => exactAxisEdge p.2) (Γ,a))
            (i,1) (i,g) := by
    have hx' : x ∈ exactAxisLine Γ a (i,1) := by simpa [exactAxisLine] using hx
    have hT (g : Deck Γ) : exactAxisLine Γ a (i,g) =
        (fun z : ℍ => (g:PSL2) • z) '' exactAxisLine Γ a (i,1) := by
      simpa [exactAxisLine] using axisSet_conjugate (a i) (g:PSL2)
    exact (word_hull_eq_core_iff_parameterChains Γ l W D (exactAxisLine Γ a)
      (exactAxisLine_range Γ a hAx) (i,1) (fun g => (i,g)) hT hx' hInt).trans
        (exactPaths_iff_ambient Γ a i)
  constructor
  · rintro ⟨x,hx,hFull⟩
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨g,y,hy,he⟩ := mem_iUnion.mp hw
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp w.property).1
    have hStable := full_word_component_stabilizer Γ l W D x hx hInt hFull g⁻¹
    have hMove : ((g⁻¹:Deck Γ):PSL2) • x = y := by
      rw [←he]
      exact inv_smul_smul (g:PSL2) y
    have hY : y ∈ connectedComponentIn (wordGraph Γ W) x :=
      hStable.subset ⟨x,mem_connectedComponentIn hx,hMove⟩
    refine ⟨i,(hCriterion i y (hi.symm ▸ hy)).mp ?_⟩
    rwa [← connectedComponentIn_eq hY]
  · rintro ⟨i,hi⟩
    let w : axialWords W := ⟨a i,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem a (Finset.mem_univ i),hAx i⟩⟩
    obtain ⟨b,hb,L,hL,hMove⟩ := hAx i
    have hx : b 0 ∈ axisSet (a i) := by
      rw [axisSet_eq_range _ _ hb _ hL hMove]
      exact mem_range_self 0
    have hw : b 0 ∈ wordGraph Γ W := mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨1,b 0,hx,one_smul PSL2 _⟩⟩
    exact ⟨b 0,hw,(hCriterion i (b 0) hx).mpr hi⟩

/-- The true hull of the given axes is a Borel full-core test. In
particular a pair is tested using just its two actual projected curves. -/
theorem measurableSet_componentCoreFull_exactAxes {S : Type*} [MeasurableSpace S] {j : ℕ}
    (Γ : S → SurfaceGroup) (hΓ : Measurable Γ) (a : S → Fin j → PSL2) (ha : Measurable a)
    (hMem : ∀ s i, a s i ∈ (Γ s).val.group) (hAx : ∀ s i, IsAxial (a s i))
    (hInt : ∀ s, (interior (CoreCover.coreDomain (Γ s).val.group)).Nonempty) :
    MeasurableSet {s | componentCoreFull (Γ s) (exactAxisWords (a s))} := by
  let R := fun s => exactAxisEdge (a s)
  let Q := (S × (Fin j × PSL2)) × (Fin j × PSL2)
  have hEval : Measurable (fun p : S × Fin j => a p.1 p.2) :=
    measurable_from_prod_countable_left (fun i => (measurable_pi_apply i).comp ha)
  have hLeft : Measurable (fun p : Q => a p.1.1 p.1.2.1) :=
    hEval.comp (measurable_fst.fst.prodMk measurable_fst.snd.fst)
  have hRight : Measurable (fun p : Q => a p.1.1 p.2.1) :=
    hEval.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have hU : Measurable (fun p : Q => p.1.2.2) := measurable_fst.snd.snd
  have hV : Measurable (fun p : Q => p.2.2) := measurable_snd.snd
  have hR : MeasurableSet {p : Q | R p.1.1 p.1.2 p.2} :=
    measurableSet_axisIntersection_of_measurable _ _
      ((hU.mul hLeft).mul hU.inv) ((hV.mul hRight).mul hV.inv)
  have hEq : {s | componentCoreFull (Γ s) (exactAxisWords (a s))} =
      ⋃ i : Fin j, {s | ∀ g : PSL2, g ∈ (Γ s).val.group →
        Relation.ReflTransGen (deckEdge Γ R s) (i,1) (i,g)} := by
    ext s
    rw [mem_iUnion]
    exact exactCoreFull_iff_paths (Γ s) (a s) (hMem s) (hAx s) (hInt s)
  rw [hEq]
  exact MeasurableSet.iUnion (fun i => measurableSet_all_deck_paths Γ hΓ R hR
    (fun _ => (i,1)) measurable_const (fun p => (i,p.2)) (measurable_const.prodMk measurable_snd))

private theorem mem_exactAxisGraph_iff {j : ℕ} (Γ : SurfaceGroup) (a : Fin j → PSL2) (z : ℍ) :
    z ∈ wordGraph Γ (exactAxisWords a) ↔
      ∃ i, IsAxial (a i) ∧ z ∈ translatedAxis Γ (a i) := by
  classical
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp w.property).1
    exact ⟨i,hi.symm ▸ (Finset.mem_filter.mp w.property).2,hi.symm ▸ hw⟩
  · rintro ⟨i,hi,hz⟩
    let w : axialWords (exactAxisWords a) := ⟨a i,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem a (Finset.mem_univ i),hi⟩⟩
    exact mem_iUnion.mpr ⟨w,hz⟩

private theorem exactAxisGraph_conjugacy {j : ℕ} (Γ Δ : SurfaceGroup) (C : PSL2)
    (hC : Γ.val.group.map (MulAut.conj C).toMonoidHom = Δ.val.group) (a : Fin j → PSL2) :
    wordGraph Δ (exactAxisWords (fun i => C*a i*C⁻¹)) =
      (fun z : ℍ => C • z) '' wordGraph Γ (exactAxisWords a) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,ht⟩ := (mem_exactAxisGraph_iff Δ _ z).mp hz
    have hi' := (WP.V5.Local.SupportConjugation.isAxial_conjugate_iff C (a i)).mp hi
    change z ∈ translatedAxis Δ (C*a i*C⁻¹) at ht
    rw [translatedAxis_conjugacy Γ Δ C hC] at ht
    obtain ⟨y,hy,rfl⟩ := ht
    exact ⟨y,(mem_exactAxisGraph_iff Γ a y).mpr ⟨i,hi',hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,ht⟩ := (mem_exactAxisGraph_iff Γ a y).mp hy
    apply (mem_exactAxisGraph_iff Δ _ _).mpr
    refine ⟨i,WP.V5.Local.SupportConjugation.isAxial_conjugate C (a i) hi,?_⟩
    change C • y ∈ translatedAxis Δ (C*a i*C⁻¹)
    rw [translatedAxis_conjugacy Γ Δ C hC]
    exact ⟨y,ht,rfl⟩

/-- The actual whole hull of the given axes is carried by the common
oriented isometry, with the same transported deck group. -/
theorem componentCoreFull_exactAxes_conjugacy {j : ℕ} (Γ Δ : SurfaceGroup) (C : PSL2)
    (hC : Γ.val.group.map (MulAut.conj C).toMonoidHom = Δ.val.group) (a : Fin j → PSL2) :
    componentCoreFull Δ (exactAxisWords (fun i => C*a i*C⁻¹)) ↔
      componentCoreFull Γ (exactAxisWords a) := by
  let e : ℍ ≃ᵢ ℍ := ⟨(Homeomorph.smul C).toEquiv,isometry_smul ℍ C⟩
  let G := wordGraph Γ (exactAxisWords a)
  have hGraph : wordGraph Δ (exactAxisWords (fun i => C*a i*C⁻¹)) = e '' G :=
    exactAxisGraph_conjugacy Γ Δ C hC a
  have hCore : CoreCover.coreDomain Δ.val.group = e '' CoreCover.coreDomain Γ.val.group :=
    conjugate_coreDomain Γ Δ C hC
  have hHull (x : ℍ) (hx : x ∈ G) :
      closedGeodesicHull (connectedComponentIn (e '' G) (e x)) =
        e '' closedGeodesicHull (connectedComponentIn G x) := by
    have h := homeomorph_image_connectedComponentIn e.toHomeomorph G x hx
    exact (congrArg closedGeodesicHull h.symm).trans (WP.V5.Local.ClusterHulls.hull_image e _)
  constructor
  · rintro ⟨y,hy,hFull⟩
    rw [hGraph] at hy hFull
    obtain ⟨x,hx,rfl⟩ := hy
    refine ⟨x,hx,?_⟩
    rw [hHull x hx,hCore] at hFull
    exact (Set.image_injective.mpr e.injective) hFull
  · rintro ⟨x,hx,hFull⟩
    refine ⟨e x,hGraph.symm ▸ (show e x ∈ e '' G from ⟨x,hx,rfl⟩),?_⟩
    rw [hGraph,hHull x hx,hFull,hCore]

private theorem translatedAxis_deckConjugate (Γ : SurfaceGroup) (d : Deck Γ) (a : PSL2) :
    translatedAxis Γ ((d:PSL2)*a*(d:PSL2)⁻¹) = translatedAxis Γ a := by
  ext x
  constructor
  · intro hx
    obtain ⟨g,y,hy,hx⟩ := mem_iUnion.mp hx
    rw [axisSet_conjugate] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    apply mem_iUnion.mpr
    refine ⟨g*d,z,hz,?_⟩
    simpa only [Subgroup.coe_mul,mul_smul] using hx
  · intro hx
    obtain ⟨g,y,hy,hx⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨g*d⁻¹,(d:PSL2) • y,?_ ,?_⟩
    · rw [axisSet_conjugate]
      exact ⟨y,hy,rfl⟩
    · simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul] using hx

private theorem translatedAxis_eq_of_conjugateOrInverse {Γ : SurfaceGroup} {a b : Deck Γ}
    (h : pslConjugateOrInverse a b) :
    translatedAxis Γ b = translatedAxis Γ a := by
  obtain ⟨d,hd|hd⟩ := h
  · rw [hd]
    exact translatedAxis_deckConjugate Γ d a
  · rw [hd]
    change translatedAxis Γ ((d:PSL2)*(a:PSL2)⁻¹*(d:PSL2)⁻¹) = _
    rw [translatedAxis_deckConjugate]
    unfold translatedAxis
    simp only [axisSet_inv]

/-- Replacing each primitive representative individually by a deck
conjugate or its inverse preserves the whole actual lifted graph. -/
theorem exactAxisWords_graph_eq_of_class {j : ℕ} (Γ : SurfaceGroup)
    (a b : Fin j → Deck Γ)
    (ha : ∀ i, IsAxial (a i : PSL2)) (hb : ∀ i, IsAxial (b i : PSL2))
    (hClass : ∀ i, pslConjugateOrInverse (a i) (b i)) :
    wordGraph Γ (exactAxisWords (fun i => (b i : PSL2))) =
      wordGraph Γ (exactAxisWords (fun i => (a i : PSL2))) := by
  ext z
  rw [mem_exactAxisGraph_iff,mem_exactAxisGraph_iff]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,ha i,translatedAxis_eq_of_conjugateOrInverse (hClass i) ▸ hi⟩
  · rintro ⟨i,_,hi⟩
    exact ⟨i,hb i,(translatedAxis_eq_of_conjugateOrInverse (hClass i)).symm ▸ hi⟩

/-- The full-core predicate depends only on the given physical classes. -/
theorem componentCoreFull_exactAxes_of_class {j : ℕ} (Γ : SurfaceGroup)
    (a b : Fin j → Deck Γ)
    (ha : ∀ i, IsAxial (a i : PSL2)) (hb : ∀ i, IsAxial (b i : PSL2))
    (hClass : ∀ i, pslConjugateOrInverse (a i) (b i)) :
    componentCoreFull Γ (exactAxisWords (fun i => (b i : PSL2))) ↔
      componentCoreFull Γ (exactAxisWords (fun i => (a i : PSL2))) := by
  unfold componentCoreFull
  rw [exactAxisWords_graph_eq_of_class Γ a b ha hb hClass]

end WP.V5.NSSecond
