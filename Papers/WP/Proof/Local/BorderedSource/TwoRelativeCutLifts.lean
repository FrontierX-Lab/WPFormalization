import Papers.WP.Proof.Local.BorderedSource.SingleRefinementGenus
import Papers.WP.Proof.Local.BorderedSource.FiniteCutRootGenus

/-! The single-refinement genus identity for the original closed models
chosen from two actual lift points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Classical BigOperators

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge GlobalFactory RegionCompletion WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (f : Fin r → Classes.Primitive Δ) (hi : Function.Injective f)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (f i)).axis)
    (Ico 0 (Classes.length Δ (f i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (f i)) (Classes.trace Δ (f j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ f
local notation "hS" => orderedCut_simple Δ f hs
local notation "hD" => orderedCut_disjoint Δ f hd
local notation "Fine" => cutData Δ f hi hs hd hf β
local notation "α" => componentEquiv Δ f hi hs hd hf β

/-- The numbered genus on the actual cut is the genus of the closed
model rooted at any original physical lift of that same chamber. -/
theorem orderedCut_genus_model_at_root (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    (Fine).genus (α (factoryVertex Δ F z hz)) =
      (OriginalBD.borderedGeometry Δ F z hz hf hS hD).genus := by
  let q := factoryVertex Δ F z hz
  let i := α q
  have hQ : (α).symm i = q := (α).symm_apply_apply q
  have hG := pieceAt_genus Δ f hi hs hd hf β i
  refine hG.symm.trans ?_
  change (OriginalBD.borderedGeometry Δ F (GlobalFactory.lift Δ F ((α).symm i))
    (lift_mem Δ F ((α).symm i)) hf hS hD).genus = _
  simp only [hQ]
  exact genus_eq_of_same_ambientComponentImage Δ hf F F _ z
    (lift_mem Δ F q) hz hS hD hS hD (factory_image_eq Δ F z hz).symm

variable {k : ℕ} (ι : Fin k ↪ Fin r)
local notation "g" => f ∘ ι
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "E" => orderedCut Δ g
local notation "Coarse" => cutData Δ g gi gs gd hf β
local notation "ε" => componentEquiv Δ g gi gs gd hf β
local notation "p" => nativeOrderedParentLabel Δ f hi hs hd hf β ι

include hi β in
/-- Both actual lift-rooted closed pieces are planar if their actual
coarser centre is planar and the inserted interior waist separates them. -/
theorem single_refinement_two_lifts_genus_zero
    (j : Fin r) (hOnly : ∀ i : Fin r, i ∉ range ι ↔ i = j)
    (o z w : ℍ) (ho : o ∈ cutOpen Δ E)
    (hz : z ∈ cutOpen Δ F) (hw : w ∈ cutOpen Δ F)
    (hzC : z ∈ cutComponent Δ E o) (hwC : w ∈ cutComponent Δ E o)
    (hNe : OrbitSurface.projection Δ w ∉ ambientComponentImage Δ F z)
    (hGenus : (OriginalBD.borderedGeometry Δ E o ho hf
      (orderedCut_simple Δ g gs) (orderedCut_disjoint Δ g gd)).genus = 0) :
    (OriginalBD.borderedGeometry Δ F z hz hf hS hD).genus = 0 ∧
      (OriginalBD.borderedGeometry Δ F w hw hf hS hD).genus = 0 := by
  let a := (Fine).edgeVertex (j,0)
  let b := (Fine).edgeVertex (j,1)
  let v := α (factoryVertex Δ F z hz)
  let u := α (factoryVertex Δ F w hw)
  let t := ε (factoryVertex Δ E o ho)
  have hE : E ⊆ F := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨ι i,Finset.mem_univ _,rfl⟩
  have hParent (x : ℍ) (hx : x ∈ cutOpen Δ F) (hxC : x ∈ cutComponent Δ E o) :
      p (α (factoryVertex Δ F x hx)) = t := by
    have hxE : x ∈ cutOpen Δ E := cutComponent_subset Δ E o hxC
    change ε (nativeCoarsenVertex Δ F E hE ((α).symm (α (factoryVertex Δ F x hx)))) = _
    rw [Equiv.symm_apply_apply]
    change ε (nativeCoarsenVertex Δ F E hE
      (ConnectedComponents.mk (⟨OrbitSurface.projection Δ x,hx⟩ : complement Δ F))) = _
    rw [nativeCoarsenVertex_of_point]
    apply congrArg ε
    exact (componentImage_iff Δ E (factoryVertex Δ E o ho)
      (⟨OrbitSurface.projection Δ x,hxE⟩ : complement Δ E)).mp (by
        rw [←factory_image_eq Δ E o ho]
        exact ⟨x,hxC,rfl⟩)
  have hv : p v = t := hParent z hz hzC
  have hu : p u = t := hParent w hw hwC
  have hvu : v ≠ u := by
    intro h
    apply hNe
    have hZ : ambientComponentImage Δ F z = componentImage Δ F ((α).symm v) := by
      simpa only [v,Equiv.symm_apply_apply] using factory_image_eq Δ F z hz
    have hW : ambientComponentImage Δ F w = componentImage Δ F ((α).symm u) := by
      simpa only [u,Equiv.symm_apply_apply] using factory_image_eq Δ F w hw
    rw [hZ,h,hW.symm]
    exact ⟨w,mem_cutComponent Δ F w hw,rfl⟩
  have hEnd {s₁ s₂ : Fin (Fine).components} (h : s₁ ≠ s₂) (hP : p s₁ = p s₂) :
      s₂ = a ∨ s₂ = b := by
    have hp := (native_ordered_coarse_parent_eq_iff Δ f hi hs hd hf β ι s₁ s₂).mp hP
    cases hp with
    | refl => exact (h rfl).elim
    | tail _ hStep =>
        obtain ⟨i,hiOmit,_,e',_,he'⟩ := hStep
        have hiJ := (hOnly i).mp hiOmit
        subst i
        fin_cases e'
        · exact Or.inl he'.symm
        · exact Or.inr he'.symm
  have hCoarse : (Coarse).genus t = 0 :=
    (orderedCut_genus_model_at_root Δ g gi gs gd hf β o ho).trans hGenus
  have hVU : (v = a ∧ u = b) ∨ (v = b ∧ u = a) := by
    rcases hEnd hvu.symm (hu.trans hv.symm) with he | he <;>
      rcases hEnd hvu (hv.trans hu.symm) with hu' | hu'
    · exact (hvu (he.trans hu'.symm)).elim
    · exact Or.inl ⟨he,hu'⟩
    · exact Or.inr ⟨he,hu'⟩
    · exact (hvu (he.trans hu'.symm)).elim
  have hAB : a ≠ b := by
    rcases hVU with ⟨he,hu'⟩ | ⟨he,hu'⟩
    · exact fun hh => hvu (he.trans (hh.trans hu'.symm))
    · exact fun hh => hvu (he.trans (hh.symm.trans hu'.symm))
  have hA : p a = t := by
    rcases hVU with ⟨he,_⟩ | ⟨_,hu'⟩
    · exact he ▸ hv
    · exact hu' ▸ hu
  have hZero : (Fine).genus a = 0 ∧ (Fine).genus b = 0 :=
    native_single_refinement_genus_zero Δ f hi hs hd hf β ι j hOnly hAB (hA.symm ▸ hCoarse)
  have hgZ := orderedCut_genus_model_at_root Δ f hi hs hd hf β z hz
  have hgW := orderedCut_genus_model_at_root Δ f hi hs hd hf β w hw
  change (Fine).genus v = _ at hgZ
  change (Fine).genus u = _ at hgW
  rcases hVU with ⟨he,hu'⟩ | ⟨he,hu'⟩
  · exact ⟨hgZ.symm.trans (he.symm ▸ hZero.1),hgW.symm.trans (hu'.symm ▸ hZero.2)⟩
  · exact ⟨hgZ.symm.trans (he.symm ▸ hZero.2),hgW.symm.trans (hu'.symm ▸ hZero.1)⟩

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge GlobalFactory RegionCompletion WP.Geometry.HyperbolicCusps

/-- A single physical insertion preserves the exact planarity of the two
newly separated components, with finite sets rather than ordered indices
as the input to the genuine finite-cut factory. -/
theorem insert_single_refinement_two_lifts_genus_zero
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (S : Finset (Classes.Primitive Δ)) (c : Classes.Primitive Δ) (hc : c ∉ S)
    (hs : ∀ a ∈ insert c S, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ a).axis)
      (Ico 0 (Classes.length Δ a)))
    (hd : ∀ a ∈ insert c S, ∀ b ∈ insert c S, a ≠ b → Disjoint (Classes.trace Δ a) (Classes.trace Δ b))
    (o y z : ℍ) (ho : o ∈ cutOpen Δ S)
    (hy : y ∈ cutOpen Δ (insert c S)) (hz : z ∈ cutOpen Δ (insert c S))
    (hyO : y ∈ cutComponent Δ S o) (hzO : z ∈ cutComponent Δ S o)
    (hSep : OrbitSurface.projection Δ z ∉ ambientComponentImage Δ (insert c S) y)
    (hGenus : (OriginalBD.borderedGeometry Δ S o ho hf
      (fun a ha => hs a (Finset.mem_insert_of_mem ha))
      (fun a ha b hb => hd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))).genus = 0) :
    (OriginalBD.borderedGeometry Δ (insert c S) y hy hf hs hd).genus = 0 ∧
      (OriginalBD.borderedGeometry Δ (insert c S) z hz hf hs hd).genus = 0 := by
  let r := S.card
  let e : Fin r ≃ S := (Finset.equivFin S).symm
  let f : Fin (r+1) → Classes.Primitive Δ := Fin.lastCases c (fun i => (e i).val)
  let ι : Fin r ↪ Fin (r+1) := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  let g := f ∘ ι
  have hie : Function.Injective (fun i : Fin r => (e i).val) := Subtype.val_injective.comp e.injective
  have hI : Function.Injective f := by
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j
    · intro _
      rfl
    · intro h
      have he : c = (e l).val := by simpa only [f,Fin.lastCases_last,Fin.lastCases_castSucc] using h
      exact (hc (he.symm ▸ (e l).property)).elim
    · intro h
      have he : (e k).val = c := by simpa only [f,Fin.lastCases_last,Fin.lastCases_castSucc] using h
      exact (hc (he ▸ (e k).property)).elim
    · intro h
      have he : (e k).val = (e l).val := by simpa only [f,Fin.lastCases_castSucc] using h
      exact congrArg Fin.castSucc (hie he)
  have hOnly (i : Fin (r+1)) : i ∉ range ι ↔ i = Fin.last r := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine iff_of_true ?_ rfl
      rintro ⟨k,hk⟩
      exact Fin.castSucc_ne_last k hk
    · exact iff_of_false (fun h => h ⟨k,rfl⟩) (Fin.castSucc_ne_last k)
  have hCoarse : orderedCut Δ g = S := by
    ext a
    simp only [orderedCut,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      simpa only [g,f,Function.comp_apply,ι,Function.Embedding.coeFn_mk,Fin.lastCases_castSucc] using (e i).property
    · intro ha
      obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
      exact ⟨i,by simpa only [g,f,Function.comp_apply,ι,Function.Embedding.coeFn_mk,Fin.lastCases_castSucc] using congrArg Subtype.val hi⟩
  have hFine : orderedCut Δ f = insert c S := by
    ext a
    simp only [orderedCut,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.lastCases ?_ (fun k => ?_) i
      · exact Or.inl (Fin.lastCases_last)
      · right
        simpa only [f,Fin.lastCases_castSucc] using (e k).property
    · rintro (rfl | ha)
      · exact ⟨Fin.last r,Fin.lastCases_last⟩
      · obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
        exact ⟨Fin.castSucc i,by simpa only [f,Fin.lastCases_castSucc] using congrArg Subtype.val hi⟩
  have hMem (i : Fin (r+1)) : f i ∈ insert c S :=
    hFine ▸ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let hSimple (i : Fin (r+1)) := hs (f i) (hMem i)
  let hDisj (i j : Fin (r+1)) (hne : i ≠ j) :=
    hd (f i) (hMem i) (f j) (hMem j) (hI.ne hne)
  let hcs := orderedCut_simple Δ g (fun i => hSimple (ι i))
  let hcd := orderedCut_disjoint Δ g (fun i j hne => hDisj (ι i) (ι j) (ι.injective.ne hne))
  let hfs := orderedCut_simple Δ f hSimple
  let hfd := orderedCut_disjoint Δ f hDisj
  have ho' : o ∈ cutOpen Δ (orderedCut Δ g) := hCoarse.symm ▸ ho
  have hy' : y ∈ cutOpen Δ (orderedCut Δ f) := hFine.symm ▸ hy
  have hz' : z ∈ cutOpen Δ (orderedCut Δ f) := hFine.symm ▸ hz
  have hyO' : y ∈ cutComponent Δ (orderedCut Δ g) o := hCoarse.symm ▸ hyO
  have hzO' : z ∈ cutComponent Δ (orderedCut Δ g) o := hCoarse.symm ▸ hzO
  have hSep' : OrbitSurface.projection Δ z ∉ ambientComponentImage Δ (orderedCut Δ f) y := hFine.symm ▸ hSep
  have hGenus' : (OriginalBD.borderedGeometry Δ (orderedCut Δ g) o ho' hf hcs hcd).genus = 0 :=
    (genus_eq_of_same_ambientComponentImage Δ hf (orderedCut Δ g) S o o ho' ho hcs hcd _ _
      (congrArg (fun F => ambientComponentImage Δ F o) hCoarse)).trans hGenus
  let : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hf
  let : Fintype (ParabolicCuspClass Δ) := Fintype.ofFinite _
  let β := (Fintype.equivFin (ParabolicCuspClass Δ)).symm
  have hZero := single_refinement_two_lifts_genus_zero Δ f hI hSimple hDisj hf β ι
    (Fin.last r) hOnly o y z ho' hy' hz' hyO' hzO' hSep' hGenus'
  have hRead (w : ℍ) (hw : w ∈ cutOpen Δ (insert c S)) (hw' : w ∈ cutOpen Δ (orderedCut Δ f)) :
      (OriginalBD.borderedGeometry Δ (insert c S) w hw hf hs hd).genus =
        (OriginalBD.borderedGeometry Δ (orderedCut Δ f) w hw' hf hfs hfd).genus :=
    genus_eq_of_same_ambientComponentImage Δ hf (insert c S) (orderedCut Δ f) w w hw hw' hs hd hfs hfd
      (congrArg (fun F => ambientComponentImage Δ F w) hFine.symm)
  exact ⟨(hRead y hy hy').trans hZero.1,(hRead z hz hz').trans hZero.2⟩

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
