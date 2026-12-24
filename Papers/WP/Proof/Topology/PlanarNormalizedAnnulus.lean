import Papers.WP.Proof.Topology.PlanarStandardRing

noncomputable section
open Set Schoenflies
open WP.Topology.PlanarSquareAnnulus WP.Topology.PlanarCrosscutClosedCells

namespace WP.Topology.PlanarNormalizedAnnulus

/-- A cylinder for the exact closed region between the unit square and a
containing Jordan curve. Its inner parametrization is fixed pointwise; its
outer parametrization is a derived homeomorphism. -/
theorem exists_square_cylinder {C : Set Plane} (hC : IsJordanCurve C)
    (hsq : Plane.closedSquare 0 1 ⊆ inside C) :
    ∃ (H : (modelCurve × unitInterval) ≃ₜ ↥(closedRegion C \ Plane.openSquare 0 1))
      (β : modelCurve ≃ₜ C),
      (∀ z, (H (z,0)).val = z.val) ∧ (∀ z, (H (z,1)).val = (β z).val) := by
  obtain ⟨K,hKi,hKo⟩ := PlanarStandardRing.exists_shell_homeomorph hC hsq
  let H := squareAnnulus.trans K
  have houter (p : modelCurve × unitInterval) : (H p).val ∈ C ↔ p.2 = 1 := by
    change (K (squareAnnulus p)).val ∈ C ↔ _
    rw [hKo,squareAnnulus_coe,supNorm_smul_nonneg _ (by linarith [p.2.property.1]),
      show Plane.supNorm p.1.val = 1 from p.1.property,mul_one]
    constructor
    · intro he
      apply Subtype.ext
      change p.2.val = 1
      linarith
    · intro he
      rw [he]
      norm_num
  let φ : modelCurve → C := fun z => ⟨(H (z,1)).val,(houter (z,1)).mpr rfl⟩
  have hφcont : Continuous φ := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hφinj : Function.Injective φ := by
    intro x y he
    have he' : H (x,1) = H (y,1) := Subtype.ext (congrArg (fun z : C => z.val) he)
    exact congrArg Prod.fst (H.injective he')
  have hφsurj : Function.Surjective φ := by
    intro y
    have hy : y.val ∈ closedRegion C \ Plane.openSquare 0 1 := by
      refine ⟨Or.inl y.property,?_⟩
      intro hyn
      have hyn' : y.val ∈ Plane.closedSquare 0 1 := by
        exact (show Plane.supNorm (y.val - 0) < 1 from hyn).le
      exact inside_subset_compl (hsq hyn') y.property
    obtain ⟨p,hp⟩ := H.surjective ⟨y.val,hy⟩
    have hpone : p.2 = 1 := (houter p).mp (by rw [hp]; exact y.property)
    refine ⟨p.1,Subtype.ext ?_⟩
    change (H (p.1,1)).val = y.val
    rw [← hpone]
    exact congrArg (fun z : ↥(closedRegion C \ Plane.openSquare 0 1) => z.val) hp
  letI : CompactSpace modelCurve := isCompact_iff_compactSpace.mp isCompact_modelCurve
  let β := IsHomeomorph.homeomorph φ
    (isHomeomorph_iff_continuous_bijective.mpr ⟨hφcont,hφinj,hφsurj⟩)
  refine ⟨H,β,?_,?_⟩
  · intro z
    have hz : (squareAnnulus (z,0)).val ∈ modelCurve := by simpa using z.property
    exact (hKi (squareAnnulus (z,0)) hz).trans (squareAnnulus_zero z)
  · intro z
    rfl

end WP.Topology.PlanarNormalizedAnnulus
