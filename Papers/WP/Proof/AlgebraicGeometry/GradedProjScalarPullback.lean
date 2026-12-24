import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarChart
import Papers.WP.Proof.AlgebraicGeometry.CartesianSquareOpenCover
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedBaseNaturality

/-! The actual projective spectrum of a graded algebra commutes with affine base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 1024

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct HomogeneousLocalization
open HomogeneousIdeal
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S A : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
  (G : ℕ → Submodule R A) [GradedAlgebra G]

private abbrev H := fun i => (G i).baseChange S
private abbrev g : G →+*ᵍ H (S := S) G := gradedProjScalarMap G

private theorem scalarExtendedIrrelevant_le_map :
    HomogeneousIdeal.irrelevant (H (S := S) G) ≤ (HomogeneousIdeal.irrelevant G).map (g (S := S) G) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  let J := (HomogeneousIdeal.irrelevant G).toIdeal.map (g (S := S) G : A →+* S ⊗[R] A)
  change a ∈ J
  change a ∈ (G n).baseChange S at ha
  rw [Submodule.baseChange_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem G hn hx)
  | zero => exact J.zero_mem
  | add x y _ _ hx hy => exact J.add_mem hx hy
  | smul s x _ hx =>
    rw [Algebra.smul_def]
    exact J.mul_mem_left (algebraMap S (S ⊗[R] A) s) hx

/-- The literal Proj map from the actual graded scalar extension. -/
def gradedProjScalarChange : Proj (H (S := S) G) ⟶ Proj G :=
  Proj.map (g (S := S) G) (scalarExtendedIrrelevant_le_map G)

/-- The coefficient morphism of an actual graded R-algebra's projective spectrum. -/
def gradedProjToCoefficients : Proj G ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap R (G 0)))

/-- The original Proj map commutes with the literal coefficient morphisms. -/
theorem gradedProjScalarChange_square :
    gradedProjScalarChange (S := S) G ≫ gradedProjToCoefficients G =
      gradedProjToCoefficients (H (S := S) G) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  unfold gradedProjScalarChange gradedProjToCoefficients
  rw [← Category.assoc, proj_map_toSpecZero, Category.assoc, ← Spec.map_comp,
    Category.assoc, ← Spec.map_comp]
  apply congrArg (Proj.toSpecZero (H (S := S) G) ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  change (1 : S) ⊗ₜ[R] algebraMap R A r = algebraMap R S r ⊗ₜ[R] (1 : A)
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul r).symm

variable {a : A}

private abbrev W := Away G a
private abbrev W' := Away (H (S := S) G) (g (S := S) G a)

local instance originalChartAlgebra : Algebra R (W G (a := a)) :=
  ((fromZeroRingHom G _).comp (algebraMap R (G 0))).toAlgebra

local instance changedChartAlgebra : Algebra S (W' (S := S) G (a := a)) :=
  ((fromZeroRingHom (H (S := S) G) _).comp (algebraMap S ((H (S := S) G) 0))).toAlgebra

private theorem gradedScalarChart_isPushout {d : ℕ} (ha : a ∈ G d) :
    IsPushout (CommRingCat.ofHom (algebraMap R (W G (a := a)))) (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (Away.map (g (S := S) G) a))
      (CommRingCat.ofHom (algebraMap S (W' (S := S) G (a := a)))) := by
  refine (CommRingCat.isPushout_tensorProduct R S (W G (a := a))).flip.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (gradedProjScalarChartOfDegree (S := S) G ha).toRingEquiv.toCommRingCatIso (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change gradedProjScalarChartOfDegree (S := S) G ha ((1 : S) ⊗ₜ[R] z) = Away.map (g (S := S) G) a z
    rw [gradedProjScalarChartOfDegree_tmul, map_one, one_mul]
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    change gradedProjScalarChartOfDegree (S := S) G ha (s ⊗ₜ[R] (1 : W G (a := a))) =
      algebraMap S (W' (S := S) G (a := a)) s
    rw [gradedProjScalarChartOfDegree_tmul, map_one, mul_one]

private theorem gradedScalarChart_isPullback {d : ℕ} (ha : a ∈ G d) :
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map (g (S := S) G) a)))
      (Spec.map (CommRingCat.ofHom (algebraMap S (W' (S := S) G (a := a)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (W G (a := a)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (gradedScalarChart_isPushout G ha)

private theorem irrelevant_le_degreeOne_span (hGen : ∀ i, G i = G 1 ^ i) :
    (HomogeneousIdeal.irrelevant G).toIdeal ≤ Ideal.span (Set.range (Subtype.val : G 1 → A)) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn a ha
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    let I : Ideal A := Ideal.span (Set.range (Subtype.val : G 1 → A))
    change a ∈ I
    change a ∈ G (n + 1) at ha
    rw [hGen (n + 1), Submodule.pow_succ] at ha
    exact Submodule.mul_induction_on' (fun x _ y hy => I.mul_mem_left x
      (Ideal.subset_span ⟨⟨y, hy⟩, rfl⟩)) (fun _ _ _ _ hx hy => I.add_mem hx hy) ha

private theorem gradedProjScalarChange_isPullback_of_homogeneousCover
    {ι : Type} (degree : ι → ℕ) (num : ι → A)
    (hdegree : ∀ i, num i ∈ G (degree i)) (hpos : ∀ i, 0 < degree i)
    (hspan : (HomogeneousIdeal.irrelevant G).toIdeal ≤ Ideal.span (Set.range num)) :
    IsPullback (gradedProjScalarChange (S := S) G) (gradedProjToCoefficients (H (S := S) G))
      (gradedProjToCoefficients G) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let 𝒰 := (Proj.affineOpenCoverOfIrrelevantLESpan G num hdegree hpos hspan).openCover
  apply isPullback_of_openCover_upperRight ⟨gradedProjScalarChange_square G⟩ 𝒰
  intro x
  change ι at x
  let a := num x
  have ha : a ∈ G (degree x) := hdegree x
  have hd : 0 < degree x := hpos x
  let l := Proj.awayι G a ha hd
  let r := Proj.awayι (H (S := S) G) (g (S := S) G a) ((g (S := S) G).map_mem ha) hd
  let α := Spec.map (CommRingCat.ofHom (Away.map (g (S := S) G) a))
  have hLocal : IsPullback α r l (gradedProjScalarChange (S := S) G) := by
    apply IsOpenImmersion.isPullback
    · exact Proj.awayι_comp_map (g (S := S) G) _ hd a ha
    · unfold l r gradedProjScalarChange
      rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen]
  have hLeft : l ≫ gradedProjToCoefficients G = Spec.map
      (CommRingCat.ofHom (algebraMap R (W G (a := a)))) := by
    change l ≫ Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap R (G 0))) = _
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  have hRight : r ≫ gradedProjToCoefficients (H (S := S) G) = Spec.map
      (CommRingCat.ofHom (algebraMap S (W' (S := S) G (a := a)))) := by
    change r ≫ Proj.toSpecZero (H (S := S) G) ≫ Spec.map (CommRingCat.ofHom (algebraMap S ((H (S := S) G) 0))) = _
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  change IsPullback (pullback.snd (gradedProjScalarChange (S := S) G) l)
    (pullback.fst (gradedProjScalarChange (S := S) G) l ≫ gradedProjToCoefficients (H (S := S) G))
    (l ≫ gradedProjToCoefficients G) (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  have h' : IsPullback α (r ≫ gradedProjToCoefficients (H (S := S) G))
      (l ≫ gradedProjToCoefficients G) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
    rw [hLeft, hRight]
    exact gradedScalarChart_isPullback G ha
  refine h'.of_iso hLocal.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, hLocal.flip.isoPullback_hom_snd]
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, hLocal.flip.isoPullback_hom_fst]

/-- The original projective spectrum commutes with any affine change of
coefficients, with its actual morphism to the coefficient base. -/
theorem gradedProjScalarChange_isPullback_allDegrees :
    IsPullback (gradedProjScalarChange (S := S) G) (gradedProjToCoefficients (H (S := S) G))
      (gradedProjToCoefficients G) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  apply gradedProjScalarChange_isPullback_of_homogeneousCover G
    (ι := Σ d : PNat, G d) (fun i => i.1) (fun i => i.2.val) (fun i => i.2.property) (fun i => i.1.2)
  classical
  intro z hz
  rw [← DirectSum.sum_support_decompose G z]
  refine Ideal.sum_mem _ fun d hd => if hzero : d = 0 then ?_ else
    Ideal.subset_span ⟨⟨⟨d, Nat.pos_iff_ne_zero.mpr hzero⟩, _⟩, rfl⟩
  convert! Ideal.zero_mem _
  subst hzero
  exact hz

/-- The degree-one generated projective spectrum uses the original
cover by degree-one generators for every affine change of coefficients. -/
theorem gradedProjScalarChange_isPullback (hGen : ∀ i, G i = G 1 ^ i) :
    IsPullback (gradedProjScalarChange (S := S) G) (gradedProjToCoefficients (H (S := S) G))
      (gradedProjToCoefficients G) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  gradedProjScalarChange_isPullback_of_homogeneousCover G (fun _ : G 1 => 1) Subtype.val
    (fun x => x.property) (fun _ => Nat.zero_lt_one) (irrelevant_le_degreeOne_span G hGen)

end WP.AlgebraicGeometry
