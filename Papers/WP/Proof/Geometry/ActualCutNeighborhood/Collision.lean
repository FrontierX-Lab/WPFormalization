import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Neighborhood

/-! Exact witnesses for failure of the original finite-cut covering.
These are actual deck translations of actual intrinsic neighborhoods; no
injectivity, disjointness or bad-configuration conclusion is a new field. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CutNeighborhood
open Set Metric WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

theorem not_injOn_iff_deck_collision
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈FiniteCut.cutOpen Δ F) (R : ℝ) :
    ¬InjOn (FiniteCut.ambientMap Δ F z) (coreNeighborhood Δ F z R) ↔
      ∃ (δ : Δ) (x : ℍ), (δ:SL(2,ℝ))∉FiniteCut.pieceGroup Δ F z ∧
        Metric.infDist x (FiniteCut.pieceDomain Δ F z)<R ∧
        Metric.infDist (δ • x) (FiniteCut.pieceDomain Δ F z)<R := by
  constructor
  · intro h
    simp only [Set.InjOn] at h
    push Not at h
    obtain ⟨p,hp,q,hq,he,hne⟩ := h
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective (FiniteCut.pieceGroup Δ F z) p
    obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective (FiniteCut.pieceGroup Δ F z) q
    change OrbitSurface.projection Δ x=OrbitSurface.projection Δ y at he
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp he
    refine ⟨δ,x,?_,(projection_mem_neighborhood Δ F z hz R x).mp hp,?_⟩
    · intro hm
      exact hne ((OrbitSurface.projection_eq_iff (FiniteCut.pieceGroup Δ F z) x y).mpr
        ⟨⟨δ.val,hm⟩,hδ⟩)
    · rw [hδ]
      exact (projection_mem_neighborhood Δ F z hz R y).mp hq
  · rintro ⟨δ,x,hnot,hx,hy⟩ hinj
    have he := hinj ((projection_mem_neighborhood Δ F z hz R x).mpr hx)
      ((projection_mem_neighborhood Δ F z hz R (δ • x)).mpr hy)
      (show FiniteCut.ambientMap Δ F z (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) x)=
        FiniteCut.ambientMap Δ F z (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) (δ • x))
        from (OrbitSurface.projection_smul Δ δ x).symm)
    obtain ⟨η,hη⟩ := (OrbitSurface.projection_eq_iff (FiniteCut.pieceGroup Δ F z) x (δ • x)).mp he
    let ηΔ : Δ := ⟨η.val,FiniteCut.pieceGroup_le Δ F z η.property⟩
    have hde : ηΔ=δ := IsCancelSMul.right_cancel ηΔ δ x hη
    apply hnot
    exact (congrArg Subtype.val hde) ▸ η.property

omit [IsCancelSMul Δ ℍ] in
theorem not_disjoint_images_iff_deck_collision
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈FiniteCut.cutOpen Δ F)
    (E : Finset (Classes.Primitive Δ)) (w : ℍ) (hw : w∈FiniteCut.cutOpen Δ E)
    (R S : ℝ) :
    ¬Disjoint (FiniteCut.ambientMap Δ F z '' coreNeighborhood Δ F z R)
      (FiniteCut.ambientMap Δ E w '' coreNeighborhood Δ E w S) ↔
      ∃ (δ : Δ) (x : ℍ),
        Metric.infDist x (FiniteCut.pieceDomain Δ F z)<R ∧
        Metric.infDist (δ • x) (FiniteCut.pieceDomain Δ E w)<S := by
  constructor
  · intro h
    obtain ⟨p,⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩ := Set.not_disjoint_iff.mp h
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective (FiniteCut.pieceGroup Δ F z) a
    obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective (FiniteCut.pieceGroup Δ E w) b
    have he : OrbitSurface.projection Δ x=OrbitSurface.projection Δ y := hea.trans heb.symm
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp he
    refine ⟨δ,x,(projection_mem_neighborhood Δ F z hz R x).mp ha,?_⟩
    rw [hδ]
    exact (projection_mem_neighborhood Δ E w hw S y).mp hb
  · rintro ⟨δ,x,hx,hy⟩
    apply Set.not_disjoint_iff.mpr
    refine ⟨OrbitSurface.projection Δ x,?_,?_⟩
    · exact ⟨OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) x,
        (projection_mem_neighborhood Δ F z hz R x).mpr hx,rfl⟩
    · exact ⟨OrbitSurface.projection (FiniteCut.pieceGroup Δ E w) (δ • x),
        (projection_mem_neighborhood Δ E w hw S (δ • x)).mpr hy,
          OrbitSurface.projection_smul Δ δ x⟩

end WP.V5.Stage1.CutNeighborhood
