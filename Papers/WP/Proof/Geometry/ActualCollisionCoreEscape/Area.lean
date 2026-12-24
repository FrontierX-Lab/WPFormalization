import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Join
import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Math.Geometry.PoincareAreaBasic

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CollisionCoreEscape
open Set Metric MeasureTheory WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FirstExteriorArc WP.V5.Local
variable (Δ:Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Genuine actual quotient area of ANY nonempty open plane region is
strictly positive. A small actual quotient-isometry ball is produced. -/
theorem actual_open_projection_area_positive (O:Set ℍ) (hO:IsOpen O) (hne:O.Nonempty) :
    0<OrbitSurface.area Δ (OrbitSurface.projection Δ '' O) := by
  obtain ⟨x,hx⟩:=hne
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hO x hx
  obtain ⟨ρ,hρ,hi⟩:=OrbitSurface.exists_ball_projection_isometry Δ x
  let τ:=min r ρ
  have hτ:0<τ:=lt_min hr hρ
  have hsub:ball x τ⊆ball x ρ:=ball_subset_ball (min_le_right _ _)
  have hinj:InjOn (OrbitSurface.projection Δ) (ball x τ) := by
    intro p hp q hq he
    exact congrArg Subtype.val (hi.injective (show
      OrbitSurface.projection Δ (⟨p,hsub hp⟩:ball x ρ)=
        OrbitSurface.projection Δ (⟨q,hsub hq⟩:ball x ρ) from he))
  have harea:=OrbitSurface.area_image Δ (s:=ball x τ) measurableSet_ball hinj
  have hpos:= (WP.Geometry.HyperbolicArea.volume_ball_pos_lt_top x τ hτ).1
  rw [←harea] at hpos
  exact hpos.trans_le (measure_mono (image_mono
    ((ball_subset_ball (min_le_left r ρ)).trans hball)))

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- The full family of selected deck translates is essential: projection
of an escaping set is disjoint from the ENTIRE original physical closed
core image. No injectivity of the new hull projection is assumed. -/
theorem actual_escape_projection_disjoint (F:Finset (Classes.Primitive Δ))
    {k:ℕ} (z:Fin k→ℍ) (O:Set ℍ)
    (hO:O⊆(⋃E:selectedComponents Δ F z,componentClosure Δ F E.val)ᶜ) :
    Disjoint (OrbitSurface.projection Δ '' O)
      (OrbitSurface.projection Δ '' (⋃E:selectedComponents Δ F z,componentClosure Δ F E.val)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  obtain ⟨E,hE⟩:=mem_iUnion.mp hy
  obtain ⟨δ,hδ⟩:=(OrbitSurface.projection_eq_iff Δ y x).mp he
  let D:selectedComponents Δ F z:=⟨translateComponent Δ F δ E.val,
    selectedComponents_translate Δ F z E.val E.property δ⟩
  apply hO hx
  apply mem_iUnion.mpr
  refine ⟨D,?_⟩
  change x∈componentClosure Δ F (translateComponent Δ F δ E.val)
  rw [componentClosure_translate]
  exact ⟨y,hE,hδ⟩

/-- Combining the true join geometry with actual quotient area yields a
physical positive-area region outside ALL original selected pants cores.
Normal finite-area cut/core identities remain explicit and unchanged. -/
theorem actual_join_core_positive_escape (F:Finset (Classes.Primitive Δ))
    (hs:∀c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    {k:ℕ} (z:Fin k→ℍ) (C D:selectedComponents Δ F z) (hCD:C≠D)
    (hp:Pairwise (fun E H:selectedComponents Δ F z=>
      Disjoint (componentClosure Δ F E.val) (componentClosure Δ F H.val)))
    (H0 H1:Subgroup PSL2)
    (hCcore:componentClosure Δ F C.val=CoreCover.coreDomain H0)
    (hDcore:componentClosure Δ F D.val=CoreCover.coreDomain H1) :
    let O:=interior (CoreCover.coreDomain (H0⊔H1))∩
      (⋃E:selectedComponents Δ F z,componentClosure Δ F E.val)ᶜ
    0<OrbitSurface.area Δ (OrbitSurface.projection Δ '' O) ∧
      Disjoint (OrbitSurface.projection Δ '' O)
        (OrbitSurface.projection Δ '' (⋃E:selectedComponents Δ F z,componentClosure Δ F E.val)) := by
  obtain ⟨ho,hne⟩:=actual_join_core_open_escape Δ F hs hd z C D hCD hp H0 H1 hCcore hDcore
  exact ⟨actual_open_projection_area_positive Δ _ ho hne,
    actual_escape_projection_disjoint Δ F z _ inter_subset_right⟩

/-- In the ORIGINAL finite-area ambient quotient, the joined core has
STRICTLY more physical area than the first selected core. The positive
escape is disjoint from ALL original deck translates, so no unjustified
quotient injectivity or area-from-perimeter inference occurs. -/
theorem actual_join_core_area_strictly_larger (F:Finset (Classes.Primitive Δ))
    (hs:∀c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    {k:ℕ} (z:Fin k→ℍ) (C D:selectedComponents Δ F z) (hCD:C≠D)
    (hp:Pairwise (fun E H:selectedComponents Δ F z=>
      Disjoint (componentClosure Δ F E.val) (componentClosure Δ F H.val)))
    (H0 H1:Subgroup PSL2)
    (hCcore:componentClosure Δ F C.val=CoreCover.coreDomain H0)
    (hDcore:componentClosure Δ F D.val=CoreCover.coreDomain H1)
    (hfinite:OrbitSurface.area Δ univ<⊤) :
    OrbitSurface.area Δ (OrbitSurface.projection Δ '' interior (componentClosure Δ F C.val))<
      OrbitSurface.area Δ (OrbitSurface.projection Δ '' interior (CoreCover.coreDomain (H0⊔H1))) := by
  let O:=interior (CoreCover.coreDomain (H0⊔H1))∩
    (⋃E:selectedComponents Δ F z,componentClosure Δ F E.val)ᶜ
  let U:=OrbitSurface.projection Δ '' interior (componentClosure Δ F C.val)
  let V:=OrbitSurface.projection Δ '' O
  let J:=OrbitSurface.projection Δ '' interior (CoreCover.coreDomain (H0⊔H1))
  obtain ⟨hOpen,hne⟩:=actual_join_core_open_escape Δ F hs hd z C D hCD hp H0 H1 hCcore hDcore
  have hVpos:0<OrbitSurface.area Δ V:=actual_open_projection_area_positive Δ O hOpen hne
  have hVopen:IsOpen V:=(OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap O hOpen
  have hSub:U⊆OrbitSurface.projection Δ '' (⋃E:selectedComponents Δ F z,componentClosure Δ F E.val) := by
    apply image_mono
    intro x hx
    exact mem_iUnion.mpr ⟨C,interior_subset hx⟩
  have hDis:Disjoint U V:=
    ((actual_escape_projection_disjoint Δ F z O inter_subset_right).mono_right hSub).symm
  have hUfinite:OrbitSurface.area Δ U≠⊤:=ne_of_lt
    ((measure_mono (subset_univ U)).trans_lt hfinite)
  have hStrict:OrbitSurface.area Δ U<OrbitSurface.area Δ (U∪V) := by
    rw [measure_union hDis hVopen.measurableSet]
    exact ENNReal.lt_add_right hUfinite hVpos.ne'
  have hCJ:componentClosure Δ F C.val⊆CoreCover.coreDomain (H0⊔H1) := by
    rw [hCcore]
    exact CoreCover.coreDomain_mono le_sup_left
  have hUJ:U⊆J:=image_mono (interior_mono hCJ)
  have hVJ:V⊆J:=image_mono inter_subset_left
  exact hStrict.trans_le (measure_mono (union_subset hUJ hVJ))

end WP.V5.Stage1.CollisionCoreEscape
