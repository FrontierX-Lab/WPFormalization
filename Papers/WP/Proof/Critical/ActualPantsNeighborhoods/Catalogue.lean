import Papers.WP.Proof.Critical.CriticalSpectrumBadEvents
import Papers.WP.Proof.RandomGeometry.PantsCutClassification

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
open scoped Classical
namespace WP.V5.Stage1.AllPantsNeighborhood
open Set WP.External WP.RandomGeometry WP.Critical
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)

/-- The COMPLETE original physical waist window is one actual ordered cut.
There is no collar restriction and no positive-cardinality assumption.
Each original cusp label and every actual pants leaf is retained. -/
theorem finite_pants_window_cut {g n:ℕ}(hg:1≤g)
    (X:G.Moduli g n (fun _=>0))(d S:ℝ)
    (hNo:¬HasIntersectingShortPants T S X) :
    ∃(k:ℕ)(κ:Fin k→H.Primitive g n X)(o:T.Orbit g n k)(_hκ:T.orbitMem o X κ)
      (leaf:Fin k→Fin (T.cut o).components),
      Function.Injective κ ∧
      (∀γ:H.Primitive g n X,
        (H.length γ∈Icc d S ∧ ∃U:Finset (Fin n),H.planarSide γ=some U ∧ U.card=2)↔
          ∃i,κ i=γ) ∧
      (∀i,PantsLeafData (T.cut o) i (leaf i)) ∧
      (∀i,H.length (κ i)∈Icc d S) ∧
      (∀i,(T.cut o).cuspSet {leaf i}=H.planarLabels (κ i)) := by
  classical
  let F:Finset (H.Primitive g n X):=(H.shortPlanar X 2 S).filter (fun γ=>d≤H.length γ)
  let κ:Fin F.card→H.Primitive g n X:=fun i=>(F.equivFin.symm i).val
  have hmem:∀i,κ i∈F:=fun i=>(F.equivFin.symm i).property
  have hdata:∀i,H.length (κ i)∈Icc d S ∧
      ∃U:Finset (Fin n),H.planarSide (κ i)=some U ∧ U.card=2:=by
    intro i
    obtain ⟨hm,hd⟩:=Finset.mem_filter.mp (hmem i)
    obtain ⟨hS,U,hU,hcard⟩:=(H.mem_shortPlanar X 2 S (κ i)).mp hm
    exact ⟨⟨hd,hS⟩,U,hU,hcard⟩
  have hinj:Function.Injective κ:=by
    intro i j he
    apply F.equivFin.symm.injective
    exact Subtype.ext he
  have hsimple:∀i,H.simple (κ i):=by
    intro i
    obtain ⟨U,hU,_⟩:=(hdata i).2
    exact H.planar_simple _ _ hU
  have hdis:∀i j,i≠j→T.disjoint (κ i) (κ j):=by
    intro i j hij
    by_contra hnd
    exact hNo ⟨κ i,κ j,hinj.ne hij,(Finset.mem_filter.mp (hmem i)).1,
      (Finset.mem_filter.mp (hmem j)).1,hnd⟩
  obtain ⟨o,ho,_⟩:=T.orbit_partition X κ hinj hsimple hdis
  have hside:∀i,H.planarSide (κ i)=some (H.planarLabels (κ i)):=by
    intro i
    obtain ⟨U,hU,_⟩:=(hdata i).2
    simp only [HyperbolicCurveGeometry.planarLabels,hU,Option.getD_some]
  have hcard:∀i,(H.planarLabels (κ i)).card=2:=by
    intro i
    obtain ⟨U,hU,hUcard⟩:=(hdata i).2
    simpa only [HyperbolicCurveGeometry.planarLabels,hU,Option.getD_some] using hUcard
  have he:∀i,∃c:Fin (T.cut o).components,PantsLeafData (T.cut o) i c ∧
      (T.cut o).cuspSet {c}=H.planarLabels (κ i):=by
    intro i
    exact planar_two_cusp_leaf_labels (T.cut o) (T.cut_stable o) i _
      ((T.planarSide_iff o X κ ho hg i _).mp (hside i)) (hcard i)
  choose leaf hleaf hlabels using he
  refine ⟨F.card,κ,o,ho,leaf,hinj,?_,hleaf,fun i=>(hdata i).1,hlabels⟩
  intro γ
  constructor
  · rintro ⟨hl,U,hU,hUc⟩
    have hγ:γ∈F:=Finset.mem_filter.mpr
      ⟨(H.mem_shortPlanar X 2 S γ).mpr ⟨hl.2,U,hU,hUc⟩,hl.1⟩
    refine ⟨F.equivFin ⟨γ,hγ⟩,?_⟩
    exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨γ,hγ⟩)
  · rintro ⟨i,rfl⟩
    exact hdata i

end WP.V5.Stage1.AllPantsNeighborhood
