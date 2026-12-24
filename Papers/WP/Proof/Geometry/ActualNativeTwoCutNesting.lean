import Papers.WP.Proof.Geometry.ActualNativeTwoCutChambers
import Papers.WP.Proof.Geometry.ActualOrderedCoarseSingleton
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarRecognition.Sides
import Papers.WP.Proof.Spectral.Supercritical.LogCuspBudget.BranchEuler

/-! The nested labelled sides in the dense cap count are strict
    inclusions of the original open planar chambers in one surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.External PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps
open WP.RandomGeometry WP.RandomGeometry.PlanarCut WP.V5.Stage1.NestedPlanarRecognition
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (κ : Fin 2 → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "K" i:max => κ ∘ keepOnlyIndex i
local notation "E" i:max => orderedCut Δ (K i)
local notation "KI" i:max => hi.comp (keepOnlyIndex i).injective
local notation "KS" i:max => (fun e : Fin 1 => hs (keepOnlyIndex i e))
local notation "KD" i:max => (fun (a b : Fin 1) h => hd (keepOnlyIndex i a) (keepOnlyIndex i b)
  ((keepOnlyIndex i).injective.ne h))
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "D₁" i:max => cutData Δ (K i) (KI i) (KS i) (KD i) hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "α₁" i:max => componentEquiv Δ (K i) (KI i) (KS i) (KD i) hf β
local notation "U" i:max b:max => nativeTwoCutSide Δ κ hi hs hd hf β i b

set_option maxHeartbeats 2200000 in
/-- The two genuine planar singleton chambers are strictly nested
    whenever their original cusp labels are. The smaller chamber avoids
    the actual outside waist, including that waist's complete trace. -/
theorem native_two_cut_nested_planar_chambers_of_cusps
    {g : ℕ} (hg : 1 ≤ g) (heuler : (∑ a : Fin (D).components, (D).genus a)+2+1 = g+(D).components)
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1))
    (b : Fin 2 → Fin 2) (hPlanar : ∀ i, (D₁ i).genus ((D₁ i).edgeVertex (0,b i)) = 0)
    (hProper : (D₁ 1).cuspSet { (D₁ 1).edgeVertex (0,b 1) } ⊂
      (D₁ 0).cuspSet { (D₁ 0).edgeVertex (0,b 0) }) :
    componentImage Δ (E 1) ((α₁ 1).symm ((D₁ 1).edgeVertex (0,b 1))) ⊂
      componentImage Δ (E 0) ((α₁ 0).symm ((D₁ 0).edgeVertex (0,b 0))) := by
  let V (i : Fin 2) := U i (b i)
  let W (i : Fin 2) := (α₁ i).symm ((D₁ i).edgeVertex (0,b i))
  let S (i : Fin 2) := componentImage Δ (E i) (W i)
  have hEF (i : Fin 2) : (E i) ⊆ F := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨keepOnlyIndex i j,Finset.mem_univ _,rfl⟩
  have hConn := cut_connected Δ κ hi hs hd hf β
  have hV (i : Fin 2) : (D).IsSide i (V i) :=
    nativeTwoCutSide_isSide Δ κ hi hs hd hf β hSep i (b i)
  have hGen (i : Fin 2) : (D).SideGenus (V i) 0 := by
    have h := nativeTwoCutSide_genus Δ κ hi hs hd hf β hSep i (b i)
    rw [hPlanar i] at h
    exact h
  have hCusp (i : Fin 2) : (D).cuspSet (V i) = (D₁ i).cuspSet { (D₁ i).edgeVertex (0,b i) } :=
    nativeTwoCutSide_cuspSet Δ κ hi hs hd hf β i (b i)
  have hProper' : (D).cuspSet (V 1) ⊂ (D).cuspSet (V 0) :=
    (hCusp 0).symm ▸ (hCusp 1).symm ▸ hProper
  have hVcard : 2 ≤ ((D).cuspSet (V 1)).card := by
    have h := WP.V5.Stage1.LogCuspBudget.planar_side_vertex_budget D
      (cut_stable Δ κ hi hs hd hf β) 1 (V 1) (hV 1) (hGen 1)
    have hpos := Finset.card_pos.mpr (hV 1).1
    omega
  have hNE : ((D).cuspSet (V 1)).Nonempty := Finset.card_pos.mp (by omega)
  have hCuts (i : Fin 2) : ∃ v, (D).IsSide i v := ⟨V i,hV i⟩
  obtain ⟨root,hRoot,_⟩ := exists_unique_genus_root D hg hConn heuler
    (fun i => ⟨V i,hV i,hGen i⟩)
  let e := vertexEquivRoot D hConn hCuts root
  have hAvoid (i : Fin 2) : e 0 ∉ V i := by
    rw [vertexEquivRoot_zero D hConn hCuts root]
    exact root_not_mem_planar_side D hConn hCuts root (by omega) i (V i) (hV i) (hGen i)
  obtain ⟨hV₀,hV₁⟩ := strict_nested_sides_forms D e (V 0) (V 1)
    (hV 0).1 (hV 1).1 (hAvoid 0) (hAvoid 1) hProper' hNE
  have hNested : V 1 ⊆ V 0 := by
    rw [hV₀]
    rcases hV₁ with hw | hw
    · rw [hw]
      exact Finset.singleton_subset_iff.mpr (by simp)
    · rw [hw]
      exact Finset.singleton_subset_iff.mpr (by simp)
  have hParent (i : Fin 2) (v : Components Δ F) :
      (α) v ∈ V i ↔ nativeTwoCutParent Δ κ i v = W i := by
    rw [mem_nativeTwoCutSide]
    unfold nativeTwoCutParentLabel
    rw [Equiv.symm_apply_apply]
    exact (α₁ i).eq_symm_apply.symm
  have hSub (i : Fin 2) (v : Components Δ F) :
      componentImage Δ F v ⊆ componentImage Δ (E i) (nativeTwoCutParent Δ κ i v) :=
    native_coarse_chamber_contains_fine Δ F (E i) (hEF i) v
  have hCount (i : Fin 2) (v : Components Δ F) {p : OrbitSurface Δ}
      (hp : p ∈ componentImage Δ F v) (hp' : p ∈ S i) : (α) v ∈ V i := by
    apply (hParent i v).mpr
    by_contra hn
    exact Set.disjoint_left.mp (componentImages_disjoint Δ (E i) hn) (hSub i v hp) hp'
  have hOut : ∃ a : Fin 2, (D).edgeVertex (0,a) ∉ V 0 := by
    have h := side_crossing D 0 (V 0) (hV 0)
    unfold Xor at h
    by_contra! hn
    have h0 := hn 0
    have h1 := hn 1
    tauto
  obtain ⟨a,ha⟩ := hOut
  let v := sideVertex Δ κ hi hs hd (0,a)
  have hLeave : (α) v ∉ V 1 := fun hm => ha (hNested hm)
  have hNotTrace {p : OrbitSurface Δ} (hp : p ∈ S 1) : p ∈ complement Δ F := by
    have hpE : p ∈ complement Δ (E 1) := ambient_image_subset Δ (E 1) _ hp
    rintro ⟨c,hc,hpc⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    fin_cases i
    · have hCl := frontier_subset_closure (trace_subset_frontier_side_vertex Δ κ hi hs hd (0,a) hpc)
      have hIn := mem_coarse_chamber_of_closure Δ F (E 1) (hEF 1) v hCl hpE
      exact Set.disjoint_left.mp (componentImages_disjoint Δ (E 1)
        (fun h => hLeave ((hParent 1 v).mpr h))) hIn hp
    · exact hpE ⟨κ 1,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩,hpc⟩
  have hSubset : S 1 ⊆ S 0 := by
    intro p hp
    let q : complement Δ F := ⟨p,hNotTrace hp⟩
    let w := ConnectedComponents.mk q
    have hw : p ∈ componentImage Δ F w := (componentImage_iff Δ F w q).mpr rfl
    have hW := (hParent 0 w).mp (hNested (hCount 1 w hw hp))
    change p ∈ componentImage Δ (E 0) (W 0)
    rw [← hW]
    exact hSub 0 w hw
  have hNot : ¬ S 0 ⊆ S 1 := by
    intro hx
    have hC : (D).cuspSet (V 0) ⊆ (D).cuspSet (V 1) := by
      intro j hj
      let w := GlobalFactory.cuspVertex Δ F (β j)
      let z := GlobalFactory.lift Δ F w
      let p := OrbitSurface.projection Δ z
      have hp : p ∈ componentImage Δ F w :=
        ⟨z,mem_cutComponent Δ F z (GlobalFactory.lift_mem Δ F w),rfl⟩
      have hw : (α) w ∈ V 0 := (Finset.mem_filter.mp hj).2
      have hW := (hParent 0 w).mp hw
      have hP : p ∈ S 0 := by
        change p ∈ componentImage Δ (E 0) (W 0)
        rw [← hW]
        exact hSub 0 w hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCount 1 w hp (hx hP)⟩
    exact (not_le_of_gt hProper') hC
  exact lt_of_le_not_ge hSubset hNot

set_option maxHeartbeats 2000000 in
/-- A pair of open cap chambers is properly nested precisely when its
    original cusp label sets are properly nested in the same order. -/
theorem native_two_cut_nested_planar_chambers_iff_cusps
    {g : ℕ} (hg : 1 ≤ g) (heuler : (∑ a : Fin (D).components, (D).genus a)+2+1 = g+(D).components)
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1))
    (b : Fin 2 → Fin 2) (hPlanar : ∀ i, (D₁ i).genus ((D₁ i).edgeVertex (0,b i)) = 0) :
    componentImage Δ (E 1) ((α₁ 1).symm ((D₁ 1).edgeVertex (0,b 1))) ⊂
      componentImage Δ (E 0) ((α₁ 0).symm ((D₁ 0).edgeVertex (0,b 0))) ↔
    (D₁ 1).cuspSet { (D₁ 1).edgeVertex (0,b 1) } ⊂
      (D₁ 0).cuspSet { (D₁ 0).edgeVertex (0,b 0) } := by
  refine ⟨?_,native_two_cut_nested_planar_chambers_of_cusps Δ κ hi hs hd hf β hg heuler hSep b hPlanar⟩
  intro hGeom
  let V (i : Fin 2) := (D₁ i).cuspSet {(D₁ i).edgeVertex (0,b i)}
  let W (i : Fin 2) := (α₁ i).symm ((D₁ i).edgeVertex (0,b i))
  let S (i : Fin 2) := componentImage Δ (E i) (W i)
  have hEF (i : Fin 2) : E i ⊆ F := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨keepOnlyIndex i j,Finset.mem_univ _,rfl⟩
  have hCusp (i : Fin 2) (j : Fin n) :
      j ∈ V i ↔ OrbitSurface.projection Δ (GlobalFactory.lift Δ F
        (GlobalFactory.cuspVertex Δ F (β j))) ∈ S i := by
    let v := GlobalFactory.cuspVertex Δ F (β j)
    let z := GlobalFactory.lift Δ F v
    let p := OrbitSurface.projection Δ z
    have hp : p ∈ componentImage Δ F v :=
      ⟨z,mem_cutComponent Δ F z (GlobalFactory.lift_mem Δ F v),rfl⟩
    have hA := native_coarse_chamber_contains_fine Δ F (E i) (hEF i) v hp
    have hLabel : j ∈ V i ↔ nativeTwoCutParent Δ κ i v = W i := by
      dsimp [V,W]
      rw [← (α₁ i).apply_eq_iff_eq,Equiv.apply_symm_apply,
        nativeTwoCutParent_cusp Δ κ hi hs hd hf β i j]
      simp only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_singleton]
    rw [hLabel]
    constructor
    · intro h
      change p ∈ componentImage Δ (E i) (W i)
      rw [← h]
      exact hA
    · intro h
      by_contra hn
      exact Set.disjoint_left.mp (componentImages_disjoint Δ (E i) hn) hA h
  have hSub : V 1 ⊆ V 0 := fun j hj => (hCusp 0 j).mpr (hGeom.le ((hCusp 1 j).mp hj))
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hSub,?_⟩
  intro he
  change V 1 = V 0 at he
  have hD : Disjoint (S 0) (S 1) :=
    native_two_cut_incomparable_planar_chambers_disjoint Δ κ hi hs hd hf β hg heuler hSep b hPlanar
      (show ¬ (V 0 ⊂ V 1 ∨ V 1 ⊂ V 0) by rw [he]; simp)
  let z := GlobalFactory.lift Δ (E 1) (W 1)
  let p := OrbitSurface.projection Δ z
  have hp : p ∈ S 1 := ⟨z,mem_cutComponent Δ (E 1) z (GlobalFactory.lift_mem Δ (E 1) (W 1)),rfl⟩
  exact Set.disjoint_left.mp hD (hGeom.le hp) hp

private theorem singleton_planar_side_endpoints {n : ℕ} (D₀ : MulticurveCutData n 1)
    (hc : D₀.ConnectedWithin Finset.univ) (S : Finset (Fin n)) (hS : D₀.PlanarSide 0 S) :
    D₀.edgeVertex (0,0) ≠ D₀.edgeVertex (0,1) ∧
      ∃ b : Fin 2, D₀.genus (D₀.edgeVertex (0,b)) = 0 ∧ D₀.cuspSet {D₀.edgeVertex (0,b)} = S := by
  obtain ⟨side₀,hU,hGen,hLabels⟩ := hS
  have hPos := Finset.card_pos.mpr hU.1
  have hComplPos := Finset.card_pos.mpr hU.2.1
  have hs : (Finset.univ \ side₀).card = D₀.components - side₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ side₀),Finset.card_univ,Fintype.card_fin]
  have hTwo : D₀.components = 2 := by
    have := OneEdgeCut.components_le_two D₀ hc
    omega
  have hOne : side₀.card = 1 := by omega
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hOne
  have hEndpoints : ∃ b : Fin 2, v = D₀.edgeVertex (0,b) :=
    (OneEdgeCut.vertex_endpoints D₀ hc v).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  obtain ⟨b,hb⟩ := hEndpoints
  have hForm : side₀ = {D₀.edgeVertex (0,b)} := hv.trans (congrArg (fun q : Fin D₀.components => ({q} : Finset (Fin D₀.components))) hb)
  refine ⟨OneEdgeCut.endpoints_ne D₀ hc hTwo,b,?_,hForm ▸ hLabels⟩
  rw [hForm] at hGen
  have hi := OneEdgeCut.singleton_internal_empty D₀ hc hTwo (D₀.edgeVertex (0,b))
  unfold MulticurveCutData.SideGenus at hGen
  simp only [hi,Finset.sum_singleton,Finset.card_empty,Finset.card_singleton,add_zero] at hGen
  omega

local notation "V" i:max b:max => (D₁ i).cuspSet { (D₁ i).edgeVertex (0,b) }
local notation "Ch" i:max b:max => componentImage Δ (E i)
  ((α₁ i).symm ((D₁ i).edgeVertex (0,b)))

/-- Actual ordered cap chambers with a test on the original fixed cusp
    labels at each waist. -/
def NestedGeometricCapTest (ok : Fin 2 → ℕ → Prop) : Prop :=
  ∃ b : Fin 2 → Fin 2,
    (∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1)) ∧
    (∀ i : Fin 2, (D₁ i).genus ((D₁ i).edgeVertex (0,b i)) = 0) ∧
    (Ch 1 (b 1)) ⊂ (Ch 0 (b 0)) ∧
    (∀ i : Fin 2, ok i (V i (b i)).card)

set_option maxHeartbeats 1000000 in
/-- The same two physical waists support the original geometric pair and
    the recorded path test, for arbitrary tests of their cusp counts. -/
theorem nested_geometric_cap_test_iff {g : ℕ} (hg : 1 ≤ g)
    (heuler : (∑ a : Fin (D).components, (D).genus a)+2+1 = g+(D).components)
    (ok : Fin 2 → ℕ → Prop) :
    NestedGeometricCapTest Δ κ hi hs hd hf β ok ↔
      ∃ S₀ S₁ : Finset (Fin n), (D).PlanarSide 0 S₀ ∧ (D).PlanarSide 1 S₁ ∧ S₁ ⊂ S₀ ∧
        ok 0 S₀.card ∧ ok 1 S₁.card := by
  constructor
  · rintro ⟨b,hSep,hPlanar,hGeom,hOk⟩
    have hPath := (native_two_cut_nested_planar_chambers_iff_cusps Δ κ hi hs hd hf β
      hg heuler hSep b hPlanar).mp hGeom
    have hPlan (i : Fin 2) : (D).PlanarSide i (V i (b i)) := by
      have hGen := nativeTwoCutSide_genus Δ κ hi hs hd hf β hSep i (b i)
      rw [hPlanar i] at hGen
      exact ⟨U i (b i),nativeTwoCutSide_isSide Δ κ hi hs hd hf β hSep i (b i),hGen,
        nativeTwoCutSide_cuspSet Δ κ hi hs hd hf β i (b i)⟩
    exact ⟨V 0 (b 0),V 1 (b 1),hPlan 0,hPlan 1,hPath,hOk 0,hOk 1⟩
  · rintro ⟨S₀,S₁,h₀,h₁,hProper,hOk₀,hOk₁⟩
    let S : Fin 2 → Finset (Fin n) := ![S₀,S₁]
    have hPlan (i : Fin 2) : (D).PlanarSide i (S i) := by
      fin_cases i
      · exact h₀
      · exact h₁
    have hData (i : Fin 2) :
        (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1) ∧
          ∃ b : Fin 2, (D₁ i).genus ((D₁ i).edgeVertex (0,b)) = 0 ∧ V i b = S i :=
      singleton_planar_side_endpoints (D₁ i) (cut_connected Δ (K i) (KI i) (KS i) (KD i) hf β)
        (S i) ((native_singleton_planar_side_iff Δ κ hi hs hd hf β i (S i)).mp (hPlan i))
    choose b hb using (fun i : Fin 2 => (hData i).2)
    have hSep (i : Fin 2) := (hData i).1
    have hGen (i : Fin 2) := (hb i).1
    have hLabels (i : Fin 2) := (hb i).2
    refine ⟨b,hSep,hGen,?_,?_⟩
    · apply (native_two_cut_nested_planar_chambers_iff_cusps Δ κ hi hs hd hf β
        hg heuler hSep b hGen).mpr
      rw [hLabels 0,hLabels 1]
      exact hProper
    · intro i
      rw [hLabels]
      fin_cases i
      · exact hOk₀
      · exact hOk₁

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
