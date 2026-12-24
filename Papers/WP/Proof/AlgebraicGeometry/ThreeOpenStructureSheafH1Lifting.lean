import Papers.WP.Proof.AlgebraicGeometry.NodeLaurentSimultaneousSectionSplitting

/-! Actual three-open kernel correction and sheaf gluing, with disjoint outer charts. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.AlgebraicGeometry.NodalH1
open AffineH1 ProjectiveH1

/-- The shared central correction is essential. No affineness of the union of
outer opens, nor any direct-image cohomology comparison, is assumed. -/
theorem global_surjective_of_three_affine_charts
    {X : Scheme.{u}} (RZ : CommRingCat.{u}) (RI : Bool → CommRingCat.{u})
    (fZ : Spec RZ ⟶ X) (fI : ∀ b, Spec (RI b) ⟶ X)
    [IsOpenImmersion fZ] [∀ b, IsOpenImmersion (fI b)]
    (hcover : fZ.opensRange ⊔ ((fI false).opensRange ⊔ (fI true).opensRange) = ⊤)
    (hdisjoint : (fI false).opensRange ⊓ (fI true).opensRange = ⊥)
    (hsplit : ∀ c : ∀ b, (structureAb X).obj.obj
        (op ((fI b).opensRange ⊓ fZ.opensRange)),
      ∃ aZ : (structureAb X).obj.obj (op fZ.opensRange),
      ∃ aI : ∀ b, (structureAb X).obj.obj (op (fI b).opensRange),
        ∀ b, abRes (structureAb X) inf_le_left (aI b) -
          abRes (structureAb X) inf_le_right aZ = c b)
    {I Q : AdditiveSheaves X} (i : structureAb X ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op ⊤)) := by
  classical
  let U : Option Bool → X.Opens | none => fZ.opensRange | some b => (fI b).opensRange
  let S := ShortComplex.mk i p w
  intro q
  have localLift (a : Option Bool) :
      Function.Surjective (p.hom.app (op (U a))) := by
    cases a with
    | none =>
      change Function.Surjective (p.hom.app (op fZ.opensRange))
      rw [← Scheme.Hom.image_top_eq_opensRange fZ]
      exact affineChart_surjective fZ i p w hS
    | some b =>
      change Function.Surjective (p.hom.app (op (fI b).opensRange))
      rw [← Scheme.Hom.image_top_eq_opensRange (fI b)]
      exact affineChart_surjective (fI b) i p w hS
  choose s hs using fun a => localLift a (abRes Q le_top q)
  have hz (b : Bool) : p.hom.app (op (U (some b) ⊓ U none))
      (abRes I inf_le_left (s (some b)) - abRes I inf_le_right (s none)) = 0 := by
    rw [map_sub, app_abRes, app_abRes, hs (some b), hs none,
      abRes_abRes, abRes_abRes, sub_self]
  choose c hc using fun b => exists_kernel_section S hS (U (some b) ⊓ U none) _ (hz b)
  obtain ⟨aZ, aI, ha⟩ := hsplit c
  let a : ∀ d, (structureAb X).obj.obj (op (U d)) | none => aZ | some b => aI b
  let v (d : Option Bool) := s d - i.hom.app (op (U d)) (a d)
  have hpair (b : Bool) : abRes I inf_le_left (v (some b)) =
      abRes I inf_le_right (v none) := by
    have hi := congrArg (i.hom.app (op (U (some b) ⊓ U none))) (ha b)
    rw [map_sub, app_abRes, app_abRes, hc] at hi
    dsimp only [v, a]
    rw [map_sub, map_sub]
    apply sub_eq_zero.mp
    calc
      _ = (abRes I inf_le_left (s (some b)) - abRes I inf_le_right (s none)) -
          (abRes I inf_le_left (i.hom.app (op (U (some b))) (aI b)) -
            abRes I inf_le_right (i.hom.app (op (U none)) aZ)) := by abel
      _ = 0 := sub_eq_zero.mpr hi.symm
  have hpair' (b : Bool) {W : X.Opens} (hI : W ≤ U (some b)) (hZ : W ≤ U none) :
      abRes I hI (v (some b)) = abRes I hZ (v none) := by
    have h := congrArg (abRes I (le_inf hI hZ)) (hpair b)
    simpa only [abRes_abRes] using h
  have empty_ext {W : X.Opens} (hW : W = ⊥) (x y : I.obj.obj (op W)) : x = y := by
    apply TopCat.Presheaf.IsSheaf.section_ext I.property
    intro z hz
    rw [hW] at hz
    exact False.elim hz
  have hcompat : TopCat.Presheaf.IsCompatible I.obj U v := by
    intro d e
    cases d with
    | none =>
      cases e with
      | none => rfl
      | some b => exact (hpair' b inf_le_right inf_le_left).symm
    | some b =>
      cases e with
      | none => exact hpair' b inf_le_left inf_le_right
      | some d =>
        cases b <;> cases d
        · rfl
        · exact empty_ext hdisjoint _ _
        · exact empty_ext ((inf_comm _ _).trans hdisjoint) _ _
        · rfl
  have hU : iSup U = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ fZ.opensRange ⊔ ((fI false).opensRange ⊔ (fI true).opensRange) := by
      rw [hcover]; trivial
    rcases hx with hx | hx | hx
    · exact Opens.mem_iSup.mpr ⟨none, hx⟩
    · exact Opens.mem_iSup.mpr ⟨some false, hx⟩
    · exact Opens.mem_iSup.mpr ⟨some true, hx⟩
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' I U ⊤
    (fun _ => homOfLE le_top) (by rw [hU]) v hcompat
  change ∀ d, abRes I le_top t = v d at ht
  have hv (d : Option Bool) : p.hom.app (op (U d)) (v d) = abRes Q le_top q := by
    have hzero : p.hom.app (op (U d)) (i.hom.app (op (U d)) (a d)) = 0 :=
      congrArg (fun z => z.hom.app (op (U d)) (a d)) w
    dsimp only [v]
    rw [map_sub, hs, hzero, sub_zero]
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext Q.property
  intro x _
  have hx : x ∈ iSup U := by rw [hU]; trivial
  obtain ⟨d, hd⟩ := Opens.mem_iSup.mp hx
  refine ⟨U d, le_top, hd, ?_⟩
  change abRes Q le_top (p.hom.app (op ⊤) t) = abRes Q le_top q
  rw [← app_abRes, ht, hv]

open WP.Geometry
open scoped WP.Geometry.ProjectiveZeroFiber
variable (K : Type u) [Field K]

/-- The actual conic discharges the simultaneous-splitting condition completely. -/
theorem conic_global_surjective {I Q : AdditiveSheaves (ProjectiveNode.conic K)}
    (i : structureAb (ProjectiveNode.conic K) ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0)
    (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op ⊤)) := by
  apply global_surjective_of_three_affine_charts
    (CommRingCat.of (NodeAlgebra.CoordinateRing K)) (fun _ => CommRingCat.of (Polynomial K))
    (nodeChart K) (infinityChart K) (conicChartRanges_cover K) (infinityCharts_disjoint K)
    ?_ i p w hS
  intro c
  exact conic_section_differences K
    (fun b => (infinityChart K b).opensRange ⊓ (nodeChart K).opensRange)
    (fun b => (conicOverlap_range K b).symm) (fun _ => inf_le_left)
    (fun _ => inf_le_right) c

end WP.AlgebraicGeometry.NodalH1
