import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.Return

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open ConvexDomain Axial
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) {k : ℕ} (z : Fin k → ℍ)

theorem shortest_line_endpoint_projection_ne_of_translated_start_min
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (C D : selectedComponents Δ F z)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0<ℓ)
    (hC : a 0∈frontier (componentClosure Δ F C.val))
    (hD : a ℓ∈componentClosure Δ F D.val)
    (hMinCD : ∀ x∈componentClosure Δ F C.val,∀ y∈componentClosure Δ F D.val,ℓ≤dist x y)
    (hMinTranslate : ∀ (δ : Δ) (E : selectedComponents Δ F z),
      E.val = translateComponent Δ F δ C.val → E ≠ D →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F D.val,ℓ≤dist x y)
    (hav : ∀ t∈Ioo 0 ℓ,∀ E : selectedComponents Δ F z,a t∉componentClosure Δ F E.val) :
    OrbitSurface.projection Δ (a 0)≠OrbitSurface.projection Δ (a ℓ) := by
  intro he
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ (a 0) (a ℓ)).mp he
  obtain ⟨w,hw,hComp⟩ := C.val.property
  have hgeo : LocallyGeodesicBoundary (componentClosure Δ F C.val) := by
    change LocallyGeodesicBoundary (closure C.val.val)
    rw [hComp]
    exact pieceDomain_locallyGeodesicBoundary Δ F hs hd w hw
  obtain ⟨P,⟨u,hu⟩,hP⟩ := normalized_complete_boundary _ hgeo (a 0) hC
  have hCclosed : a 0∈componentClosure Δ F C.val :=
    (componentClosure_closed Δ F C.val).frontier_subset hC
  have hPclosed : range (conjugateAxis P)⊆componentClosure Δ F C.val :=
    hP.trans (componentClosure_closed Δ F C.val).frontier_subset
  obtain ⟨hDom,hpres⟩ := endpoint_return_preserves_line_of_translated_start_min Δ F z C D a ha ℓ hℓ
    hCclosed hD hMinCD hMinTranslate P u hu hPclosed δ hδ
  obtain ⟨q,hq⟩ := shift_of_line_preserved Δ a ha δ hpres
  have hqℓ : q=ℓ := by
    have hh := ha.injective ((hq 0).symm.trans hδ)
    simpa only [zero_add] using hh
  obtain ⟨ε,hε,hεℓ,hneg⟩ := actual_frontier_negative_entry Δ F hs hd C.val a ha ℓ hℓ hC
    (fun t ht => hav t ht C)
  have hnegD : δ • a (-ε)∈componentClosure Δ F D.val :=
    hDom.symm.subset ⟨a (-ε),hneg,rfl⟩
  have hshift : δ • a (-ε)=a (ℓ-ε) := by
    calc
      δ • a (-ε)=a (-ε+q) := hq (-ε)
      _=a (ℓ-ε) := congrArg a (by rw [hqℓ];ring)
  exact hav (ℓ-ε) ⟨by linarith,by linarith⟩ D (hshift ▸ hnegD)

/-- The endpoint pair is treated on the actual cut geometry. It cannot
project to one point: nearest feet force a common line, while the genuine
half-plane germ and signed deck shift put an internal point back in a core. -/
theorem shortest_line_endpoint_projection_ne
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (C D : selectedComponents Δ F z) (hCD : C≠D)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0<ℓ)
    (hC : a 0∈frontier (componentClosure Δ F C.val))
    (hD : a ℓ∈componentClosure Δ F D.val)
    (hmin : ∀ E H : selectedComponents Δ F z,E≠H →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F H.val,ℓ≤dist x y) :
    OrbitSurface.projection Δ (a 0)≠OrbitSurface.projection Δ (a ℓ) := by
  exact shortest_line_endpoint_projection_ne_of_translated_start_min Δ F z hs hd C D a ha ℓ hℓ
    hC hD (hmin C D hCD) (fun _ E _ hne => hmin E D hne)
    (shortest_line_avoids_all_selected Δ F z C D hCD a ha ℓ hℓ
      ((componentClosure_closed Δ F C.val).frontier_subset hC) hD hmin)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
lemma selected_core_point_ne_avoiding_internal
    (a : ℝ → ℍ) (ℓ : ℝ)
    (havoid : ∀ t∈Ioo 0 ℓ,∀ E : selectedComponents Δ F z,a t∉componentClosure Δ F E.val)
    (C : selectedComponents Δ F z) (x : ℍ) (hx : x∈componentClosure Δ F C.val)
    (t : ℝ) (ht : t∈Ioo 0 ℓ) :
    OrbitSurface.projection Δ x≠OrbitSurface.projection Δ (a t) := by
  intro he
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ x (a t)).mp he
  let E : selectedComponents Δ F z :=
    ⟨translateComponent Δ F δ C.val,selectedComponents_translate Δ F z C.val C.property δ⟩
  apply havoid t ht E
  rw [show E.val=translateComponent Δ F δ C.val from rfl,componentClosure_translate]
  exact ⟨x,hx,hδ⟩

theorem shortest_line_projected_closed_injective_of_translated_start_min
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (C D : selectedComponents Δ F z)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0<ℓ)
    (hC : a 0∈frontier (componentClosure Δ F C.val))
    (hD : a ℓ∈componentClosure Δ F D.val)
    (hMinCD : ∀ x∈componentClosure Δ F C.val,∀ y∈componentClosure Δ F D.val,ℓ≤dist x y)
    (hMinTranslate : ∀ (δ : Δ) (E : selectedComponents Δ F z),
      E.val = translateComponent Δ F δ C.val → E ≠ D →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F D.val,ℓ≤dist x y)
    (hav : ∀ t∈Ioo 0 ℓ,∀ E : selectedComponents Δ F z,a t∉componentClosure Δ F E.val) :
    InjOn (OrbitSurface.projection Δ ∘ a) (Icc 0 ℓ) := by
  have hxC := (componentClosure_closed Δ F C.val).frontier_subset hC
  have hI : InjOn (OrbitSurface.projection Δ ∘ a) (Ioo 0 ℓ) := by
    intro s hs t ht he
    by_contra hne
    have hRepeat := shortest_line_no_interior_repeat_of_translated_start_min Δ F z C D a ha ℓ
      hxC hD hMinCD hMinTranslate hav
    rcases lt_or_gt_of_ne hne with h | h
    · exact hRepeat s t hs.1 h ht.2 he
    · exact hRepeat t s ht.1 h hs.2 he.symm
  have hE := shortest_line_endpoint_projection_ne_of_translated_start_min Δ F z hs hd C D a ha ℓ hℓ
    hC hD hMinCD hMinTranslate hav
  intro s hsI t htI he
  change OrbitSurface.projection Δ (a s)=OrbitSurface.projection Δ (a t) at he
  by_cases hs0 : s=0
  · subst s
    by_cases ht0 : t=0
    · exact ht0.symm
    by_cases htℓ : t=ℓ
    · subst t
      exact False.elim (hE he)
    have ht : t∈Ioo 0 ℓ := ⟨lt_of_le_of_ne htI.1 (Ne.symm ht0),lt_of_le_of_ne htI.2 htℓ⟩
    exact False.elim (selected_core_point_ne_avoiding_internal Δ F z a ℓ hav C (a 0) hxC t ht he)
  by_cases hsℓ : s=ℓ
  · subst s
    by_cases ht0 : t=0
    · subst t
      exact False.elim (hE he.symm)
    by_cases htℓ : t=ℓ
    · exact htℓ.symm
    have ht : t∈Ioo 0 ℓ := ⟨lt_of_le_of_ne htI.1 (Ne.symm ht0),lt_of_le_of_ne htI.2 htℓ⟩
    exact False.elim (selected_core_point_ne_avoiding_internal Δ F z a ℓ hav D (a ℓ) hD t ht he)
  have hs : s∈Ioo 0 ℓ := ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0),lt_of_le_of_ne hsI.2 hsℓ⟩
  by_cases ht0 : t=0
  · subst t
    exact False.elim (selected_core_point_ne_avoiding_internal Δ F z a ℓ hav C (a 0) hxC s hs he.symm)
  by_cases htℓ : t=ℓ
  · subst t
    exact False.elim (selected_core_point_ne_avoiding_internal Δ F z a ℓ hav D (a ℓ) hD s hs he.symm)
  have ht : t∈Ioo 0 ℓ := ⟨lt_of_le_of_ne htI.1 (Ne.symm ht0),lt_of_le_of_ne htI.2 htℓ⟩
  exact hI hs ht he

theorem shortest_line_projected_closed_injective
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (C D : selectedComponents Δ F z) (hCD : C≠D)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0<ℓ)
    (hC : a 0∈frontier (componentClosure Δ F C.val))
    (hD : a ℓ∈componentClosure Δ F D.val)
    (hmin : ∀ E H : selectedComponents Δ F z,E≠H →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F H.val,ℓ≤dist x y) :
    InjOn (OrbitSurface.projection Δ ∘ a) (Icc 0 ℓ) := by
  exact shortest_line_projected_closed_injective_of_translated_start_min Δ F z hs hd C D a ha ℓ hℓ
    hC hD (hmin C D hCD) (fun _ E _ hne => hmin E D hne)
    (shortest_line_avoids_all_selected Δ F z C D hCD a ha ℓ hℓ
      ((componentClosure_closed Δ F C.val).frontier_subset hC) hD hmin)

end WP.V5.Stage1.FirstExteriorArc
