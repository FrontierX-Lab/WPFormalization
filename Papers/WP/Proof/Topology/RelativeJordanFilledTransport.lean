import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact

/-! A compactly supported change in a punctured chart extends over the
omitted point and fixes its germ. -/

noncomputable section
set_option autoImplicit false

open Set Function Filter Topology

namespace WP.Topology

private def compactSupportPuncturedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {root : X} (e : ({p : X // p ≠ root}) ≃ₜ Y) (f : Y → Y) (p : X) : X := by
  classical
  exact if hp : p ≠ root then (e.symm (f (e ⟨p,hp⟩))).val else p

private theorem compactSupportPuncturedMap_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {root : X} (e : ({p : X // p ≠ root}) ≃ₜ Y) (f : Y → Y) (p : X) (hp : p ≠ root) :
    compactSupportPuncturedMap e f p = (e.symm (f (e ⟨p,hp⟩))).val := by
  simp [compactSupportPuncturedMap,hp]

private theorem compactSupportPuncturedMap_continuous {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {root : X} (e : ({p : X // p ≠ root}) ≃ₜ Y)
    (f : Y → Y) (hf : Continuous f) (K : Set Y) (hK : IsCompact K) (hId : EqOn f id Kᶜ) :
    Continuous (compactSupportPuncturedMap e f) := by
  let C : Set X := (Subtype.val ∘ e.symm) '' K
  have hC : IsCompact C := hK.image (continuous_subtype_val.comp e.symm.continuous)
  have hC' : root ∉ C := by rintro ⟨y,_,he⟩; exact (e.symm y).property he
  have hO : IsOpen (({root} : Set X)ᶜ) := isClosed_singleton.isOpen_compl
  have hOn : ContinuousOn (compactSupportPuncturedMap e f) (({root} : Set X)ᶜ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : ({root} : Set X)ᶜ.domRestrict (compactSupportPuncturedMap e f) =
        fun p : ({p : X // p ≠ root}) => (e.symm (f (e p))).val :=
      funext fun p => compactSupportPuncturedMap_eq e f p.val p.property
    rw [he]
    exact continuous_subtype_val.comp (e.symm.continuous.comp (hf.comp e.continuous))
  have hId' : EqOn (compactSupportPuncturedMap e f) id Cᶜ := by
    intro p hp
    by_cases hp' : p = root
    · simp [compactSupportPuncturedMap,hp']
    · have hP : e ⟨p,hp'⟩ ∈ Kᶜ := by
        intro h
        exact hp ⟨_,h,congrArg Subtype.val (e.symm_apply_apply ⟨p,hp'⟩)⟩
      rw [compactSupportPuncturedMap_eq e f p hp',hId hP,id_eq,e.symm_apply_apply]
      rfl
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p = root
  · subst p
    apply continuous_id.continuousAt.congr
    have hNear : ∀ᶠ p in 𝓝 root, p ∈ Cᶜ := hC.isClosed.isOpen_compl.mem_nhds hC'
    filter_upwards [hNear] with p hp
    exact (hId' hp).symm
  · have hp' : p ∈ ({root} : Set X)ᶜ := hp
    exact (hOn p hp').continuousAt (hO.mem_nhds hp')

/-- Extend a chart homeomorphism with compact support across the
omitted point while retaining all points of the original chart. -/
theorem exists_homeomorph_extending_compactly_supported_punctured_chart {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (root : X) (e : ({p : X // p ≠ root}) ≃ₜ Y) (f : Y ≃ₜ Y)
    (K : Set Y) (hK : IsCompact K) (hId : EqOn f id Kᶜ) :
    ∃ F : X ≃ₜ X, F root = root ∧
      (∀ p : {p : X // p ≠ root}, F p.val = (e.symm (f (e p))).val) := by
  let F := compactSupportPuncturedMap e f
  let G := compactSupportPuncturedMap e f.symm
  have hG : EqOn f.symm id Kᶜ := by
    intro y hy
    exact (f.symm_apply_eq).mpr (hId hy).symm
  have hLeft : Function.LeftInverse G F := by
    intro p
    by_cases hp : p = root
    · simp [F,G,compactSupportPuncturedMap,hp]
    · have hFp : F p ≠ root := by
        change compactSupportPuncturedMap e f p ≠ root
        rw [compactSupportPuncturedMap_eq e f p hp]
        exact (e.symm (f (e ⟨p,hp⟩))).property
      change compactSupportPuncturedMap e f.symm (compactSupportPuncturedMap e f p) = p
      rw [compactSupportPuncturedMap_eq e f.symm _ hFp]
      rw [show (⟨F p,hFp⟩ : {p : X // p ≠ root}) = e.symm (f (e ⟨p,hp⟩)) from
        Subtype.ext (compactSupportPuncturedMap_eq e f p hp),e.apply_symm_apply,f.symm_apply_apply,e.symm_apply_apply]
  have hRight : Function.RightInverse G F := by
    intro p
    by_cases hp : p = root
    · simp [F,G,compactSupportPuncturedMap,hp]
    · have hGp : G p ≠ root := by
        change compactSupportPuncturedMap e f.symm p ≠ root
        rw [compactSupportPuncturedMap_eq e f.symm p hp]
        exact (e.symm (f.symm (e ⟨p,hp⟩))).property
      change compactSupportPuncturedMap e f (compactSupportPuncturedMap e f.symm p) = p
      rw [compactSupportPuncturedMap_eq e f _ hGp]
      rw [show (⟨G p,hGp⟩ : {p : X // p ≠ root}) = e.symm (f.symm (e ⟨p,hp⟩)) from
        Subtype.ext (compactSupportPuncturedMap_eq e f.symm p hp),e.apply_symm_apply,f.apply_symm_apply,e.symm_apply_apply]
  let h : X ≃ₜ X := ⟨⟨F,G,hLeft,hRight⟩,
    compactSupportPuncturedMap_continuous e f f.continuous K hK hId,
    compactSupportPuncturedMap_continuous e f.symm f.symm.continuous K hK hG⟩
  refine ⟨h,?_,fun p => compactSupportPuncturedMap_eq e f p.val p.property⟩
  change F root = root
  simp [F,compactSupportPuncturedMap]

#print axioms exists_homeomorph_extending_compactly_supported_punctured_chart

end WP.Topology
