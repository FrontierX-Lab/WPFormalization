import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverPairClassification
import Papers.WP.Proof.Geometry.ActualNativeStarSingleton

/-! Recover the true native singleton cap catalogue entries of each
ordered two-waist star in the original cubic moment. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.RandomGeometry WP.RandomGeometry.PlanarCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (X : G.Moduli g n (fun _=>0))
local notation "B" => A.model g n X
local notation "C" => NativeCrossoverCandidates A hc T β X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local notation "L" => crossoverCapLength g
local instance : DiscreteTopology (l).group := chosenSourceLift_discrete (BorderedGeometry.surface B)
local instance : IsCancelSMul (l).group ℍ := chosenSourceLift_free (BorderedGeometry.surface B)

/-- Every jointly counted native disjoint-star entry recovers an original
band-specific singleton cap with exactly its original waist. -/
theorem native_crossover_star_recovers_singleton (hg : 1≤g)
    (d : NativeCrossoverDisjointCandidates A hc T β X) (i : Fin 2) :
    ∃ s : C, s.1 = d.1 i ∧
      s.2.2.val = keepOnlyMarkedWindow d.2.2.val i ∧
      nativeCrossoverPlanarLabels A hc T β X s = (generalPlanarOrbitLabel T d.2.1).labelSet i := by
  let σ := d.2.2.val
  let τ := keepOnlyMarkedWindow σ i
  let D := descriptor B (hc g n X) l (β X) σ
  let k (j : Fin 2) := (d.1 j).val+2
  let f := generalPlanarOrbitLabel T d.2.1
  let I : (generalPlanarStarCut g n 2 k f).Isomorphism D :=
    (generalPlanarOrbitLabelIso T d.2.1).trans d.2.2.property.some.symm
  let κ := nativeTuple B (hc g n X) l σ
  let hI := nativeTuple_injective B (hc g n X) l σ
  let hS := nativeTuple_simple B (hc g n X) l σ
  let hD := nativeTuple_disjoint B (hc g n X) l σ
  let hf := source_lift_finite_area (BorderedGeometry.surface B) (hc g n X) l
  let D₁ := descriptor B (hc g n X) l (β X) τ
  obtain ⟨b,hGenus,hSep,hSideGenus,hCusp⟩ :=
    MarkedCut.native_star_two_keep_only_planar_leaf (l).group κ hI hS hD hf (β X) k f I i
  let v : Fin D₁.components := D₁.edgeVertex (0,b)
  have hSide : D₁.PlanarSide 0 (f.labelSet i) := ⟨{v},hSep,hSideGenus,hCusp⟩
  obtain ⟨o,ho,_⟩ := exists_unique_catalogue A T hc X (β X) τ
  have hPlanar : (T.cut o).PlanarSide 0 (f.labelSet i) := (ho.some.planarSide _ _).mp hSide
  let p : GeneralPlanarStarOrbit T g n 1 (fun _ => k i) :=
    ⟨o,one_edge_exists_generalPlanarStar_iso (T.cut o) hg rfl _ (T.cut_connected o) (T.cut_euler o)
      (fun j => Fin.eq_zero j ▸ ⟨f.labelSet i,hPlanar,f.labelSet_card i⟩)⟩
  let s : C := ⟨d.1 i,p,τ,ho⟩
  let v₀ := nativeCrossoverPlanarVertex A hc T β X s
  have hvg : D₁.genus v₀ = 0 := (native_crossover_planar_vertex_shape A hc T β X s).1
  let J := ho.some
  have hvtag : J.vertexEquiv v = originalCapOrbitChild T p :=
    original_cap_orbit_child_unique T hg p _ ((J.genus_eq v).trans hGenus)
  have hv₀tag : J.vertexEquiv v₀ = originalCapOrbitChild T p :=
    original_cap_orbit_child_unique T hg p _ ((J.genus_eq v₀).trans hvg)
  have he : v₀ = v := J.vertexEquiv.injective (hv₀tag.trans hvtag.symm)
  refine ⟨s,rfl,rfl,?_⟩
  change D₁.cuspSet {v₀} = f.labelSet i
  rwa [he]


/-- The ordered distinct pairs retained in the disjoint, non-nested
sector of the literal native cap catalogue. Their physical chambers
are disjoint by `native_crossover_cap_chambers_disjoint`. -/
def nativeCrossoverDisjointPairs : Finset (C × C) :=
  (Finset.univ : Finset C).offDiag.filter fun q =>
    ¬ (nativeCrossoverPlanarLabels A hc T β X q.1 ⊂ nativeCrossoverPlanarLabels A hc T β X q.2 ∨
      nativeCrossoverPlanarLabels A hc T β X q.2 ⊂ nativeCrossoverPlanarLabels A hc T β X q.1)

open WP.Geometry.HyperbolicThin in
/-- The native star statistic is exactly the original ordered disjoint
pair count, with neither omission nor multiplicity of the physical pair. -/
theorem native_crossover_disjoint_pairs_card_eq (hg : 1≤g) (hL : L < 2*epsilon) :
    (nativeCrossoverDisjointPairs A hc T β X).card =
      Fintype.card (NativeCrossoverDisjointCandidates A hc T β X) := by
  let D := NativeCrossoverDisjointCandidates A hc T β X
  let R := nativeCrossoverDisjointPairs A hc T β X
  let waist (s : C) := s.2.2.val.val 0
  let labels (s : C) := nativeCrossoverPlanarLabels A hc T β X s
  have hWaist : Function.Injective waist := native_crossover_waist_injective A hc T X (chosenSourceLift (A.model g n X).surface) (β X) hg
  have hRec (d : D) (i : Fin 2) : ∃ s : C, s.1 = d.1 i ∧
      waist s = d.2.2.val.val i ∧ labels s = (generalPlanarOrbitLabel T d.2.1).labelSet i := by
    obtain ⟨s,hBand,hWindow,hLabel⟩ := native_crossover_star_recovers_singleton A hc T β X hg d i
    refine ⟨s,hBand,?_,hLabel⟩
    change s.2.2.val.val 0 = _
    rw [hWindow]
    rfl
  choose f hBand hCurve hLabels using hRec
  let read (d : D) : ↥R := ⟨(f d 0,f d 1),by
    have hf : f d 0 ≠ f d 1 := by
      intro h
      have he := (hCurve d 0).symm.trans ((congrArg waist h).trans (hCurve d 1))
      exact (d.2.2.val.property.1.ne (by decide : (0:Fin 2) ≠ 1)) he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hf⟩,?_⟩
    change ¬ (labels (f d 0) ⊂ labels (f d 1) ∨ labels (f d 1) ⊂ labels (f d 0))
    rw [hLabels d 0,hLabels d 1]
    let shape := generalPlanarOrbitLabel T d.2.1
    have hDis : Disjoint (shape.labelSet 0) (shape.labelSet 1) := shape.labelSet_disjoint (by decide)
    have hNon (i : Fin 2) : (shape.labelSet i).Nonempty := Finset.card_pos.mp (by rw [shape.labelSet_card]; omega)
    rintro (h | h)
    · obtain ⟨j,hj⟩ := hNon 0
      exact Finset.disjoint_left.mp hDis hj ((Finset.ssubset_iff_subset_ne.mp h).1 hj)
    · obtain ⟨j,hj⟩ := hNon 1
      exact Finset.disjoint_left.mp hDis ((Finset.ssubset_iff_subset_ne.mp h).1 hj) hj⟩
  have hinj : Function.Injective read := by
    intro d e h
    have hp : (f d 0,f d 1) = (f e 0,f e 1) := congrArg Subtype.val h
    have hf (i : Fin 2) : f d i = f e i := by
      fin_cases i
      · exact congrArg Prod.fst hp
      · exact congrArg Prod.snd hp
    have hj : d.1 = e.1 := funext (fun i =>
      (hBand d i).symm.trans ((congrArg (fun s : C => s.1) (hf i)).trans (hBand e i)))
    have hc : d.2.2.val.val = e.2.2.val.val := by
      funext i
      exact (hCurve d i).symm.trans ((congrArg waist (hf i)).trans (hCurve e i))
    rcases d with ⟨j,o,σ,hσ⟩
    rcases e with ⟨j',o',τ,hτ⟩
    dsimp only at hj hc
    subst j'
    have hστ : σ = τ := Subtype.ext hc
    subst τ
    have hoo : o = o' := Subtype.ext (T.cut_classifies o.val o'.val ⟨hσ.some.symm.trans hτ.some⟩)
    subst o'
    rfl
  have hsurj : Function.Surjective read := by
    intro q
    obtain ⟨hq,hLabels⟩ := Finset.mem_filter.mp q.property
    have hne := (Finset.mem_offDiag.mp hq).2.2
    let s : Fin 2 → C := ![q.val.1,q.val.2]
    have hs : Function.Injective s := by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    obtain ⟨d,hd⟩ := native_crossover_disjoint_candidate A hc T β X hg hL s hs hLabels
    have he (i : Fin 2) : f d i = s i := by
      apply hWaist
      exact (hCurve d i).trans (congrArg (fun ω : Window B 2 L => ω.val i) hd)
    exact ⟨d,Subtype.ext (Prod.ext (he 0) (he 1))⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective read ⟨hinj,hsurj⟩).symm

end WP.V5.DenseCapCount
