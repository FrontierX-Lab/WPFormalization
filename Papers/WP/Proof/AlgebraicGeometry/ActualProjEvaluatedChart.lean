import Papers.WP.Proof.AlgebraicGeometry.ActualProjChartReadout
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback

/-! The original scheme point defined by evaluating a homogeneous chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B L σ τ : Type} [CommRing A] [CommRing B] [CommRing L]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]

/-- Evaluating the actual zero-degree localization uses the original unit denominator. -/
def actualProjChartEvaluation (e : B →+* L) (s : B) (hs : IsUnit (e s)) :
    Away H s →+* L :=
  (IsLocalization.Away.lift (S := Localization.Away s) (g := e) s hs).comp (algebraMap _ _)

theorem actualProjChartEvaluation_mk (e : B →+* L) {s z : B} {d : ℕ}
    (hs : IsUnit (e s)) (hd : s ∈ H d) (k : ℕ) (hz : z ∈ H (k • d)) :
    actualProjChartEvaluation e s hs (Away.mk H hd k z hz) * (e s) ^ k = e z := by
  let p := Away.mk H hd k z hz
  have hh : p.val * algebraMap B (Localization.Away s) (s ^ k) =
      algebraMap B (Localization.Away s) z := by
    dsimp only [p]
    rw [Away.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec (Localization.Away s) z
      (⟨s ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers s)
  let l : Localization.Away s →+* L := IsLocalization.Away.lift s hs
  have he := congrArg l hh
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at he
  exact he

private theorem evaluation_zeroDegree (e : B →+* L) {s : B} (hs : IsUnit (e s)) (a : H 0) :
    actualProjChartEvaluation e s hs (fromZeroRingHom H _ a) = e a := by
  let l : Localization.Away s →+* L := IsLocalization.Away.lift s hs
  change l (Localization.mk (a : B) (1 : Submonoid.powers s)) = e a
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]

/-- The literal affine chart yields an actual morphism from the test spectrum. -/
def actualProjEvaluatedChartPoint (e : B →+* L) {s : B} {d : ℕ}
    (hs : IsUnit (e s)) (h : s ∈ H d) (hd : 0 < d) :
    Spec (CommRingCat.of L) ⟶ Proj H :=
  Spec.map (CommRingCat.ofHom (actualProjChartEvaluation e s hs)) ≫ Proj.awayι H s h hd

/-- A chart readout respects the original homogeneous evaluation after precomposition. -/
theorem actualProjEvaluatedChartPoint_comp_readout (e : B →+* L)
    (f : G →+*ᵍ H) (i : Proj H ⟶ Proj G) (hi : ActualProjChartReadout f i)
    {s : A} {d : ℕ} (hs : IsUnit (e (f s))) (h : s ∈ G d) (hd : 0 < d) :
    actualProjEvaluatedChartPoint e hs (f.map_mem h) hd ≫ i =
      actualProjEvaluatedChartPoint (e.comp f.toRingHom) hs h hd := by
  let l : Away H (f s) →+* L := actualProjChartEvaluation (H := H) e (f s) hs
  let r : Away G s →+* L := actualProjChartEvaluation (H := G) (e.comp f.toRingHom) s hs
  have he : l.comp (Away.map f s) = r := by
    apply RingHom.ext
    intro y
    obtain ⟨k, z, hz, rfl⟩ := Away.mk_surjective G h y
    change l (Away.map f s (Away.mk G h k z hz)) = r (Away.mk G h k z hz)
    rw [Away.map_mk]
    apply (hs.pow k).mul_left_inj.mp
    exact (actualProjChartEvaluation_mk (H := H) e hs (f.map_mem h) k (f.map_mem hz)).trans
      (actualProjChartEvaluation_mk (H := G) (e.comp f.toRingHom) hs h k hz).symm
  unfold actualProjEvaluatedChartPoint
  rw [Category.assoc, hi h hd, ← Spec.map_comp_assoc]
  change Spec.map (CommRingCat.ofHom (l.comp (Away.map f s))) ≫ _ =
    Spec.map (CommRingCat.ofHom r) ≫ _
  rw [he]

/-- Testing the same evaluated point over another ring applies the literal coefficient map. -/
theorem actualProjEvaluatedChartPoint_precomp_Spec {T : Type} [CommRing T]
    (e : B →+* L) (k : L →+* T) {s : B} {d : ℕ}
    (hs : IsUnit (e s)) (h : s ∈ H d) (hd : 0 < d) :
    Spec.map (CommRingCat.ofHom k) ≫ actualProjEvaluatedChartPoint e hs h hd =
      actualProjEvaluatedChartPoint (k.comp e) (hs.map k) h hd := by
  let l : Away H s →+* L := actualProjChartEvaluation (H := H) e s hs
  let r : Away H s →+* T := actualProjChartEvaluation (H := H) (k.comp e) s (hs.map k)
  have he : k.comp l = r := by
    apply RingHom.ext
    intro y
    obtain ⟨m, z, hz, rfl⟩ := Away.mk_surjective H h y
    change k (l (Away.mk H h m z hz)) = r (Away.mk H h m z hz)
    apply ((hs.map k).pow m).mul_left_inj.mp
    have h₁ := congrArg k (actualProjChartEvaluation_mk (H := H) e hs h m hz)
    rw [map_mul, map_pow] at h₁
    exact h₁.trans (actualProjChartEvaluation_mk (H := H) (k.comp e) (hs.map k) h m hz).symm
  unfold actualProjEvaluatedChartPoint
  rw [← Spec.map_comp_assoc]
  change Spec.map (CommRingCat.ofHom (k.comp l)) ≫ _ = Spec.map (CommRingCat.ofHom r) ≫ _
  rw [he]

/-- The original affine test point lies over its literal coefficient morphism. -/
theorem actualProjEvaluatedChartPoint_over {R : Type} [CommRing R] [Algebra R B] [Algebra R L]
    {H : ℕ → Submodule R B} [GradedAlgebra H]
    (e : B →ₐ[R] L) {s : B} {d : ℕ} (hs : IsUnit (e s)) (h : s ∈ H d) (hd : 0 < d) :
    actualProjEvaluatedChartPoint e.toRingHom hs h hd ≫ gradedProjToCoefficients H =
      Spec.algebraMap R L := by
  unfold actualProjEvaluatedChartPoint gradedProjToCoefficients
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change actualProjChartEvaluation e.toRingHom s hs
      (fromZeroRingHom H _ (algebraMap R (H 0) a)) = algebraMap R L a
  rw [evaluation_zeroDegree]
  exact e.commutes a

end WP.AlgebraicGeometry.MarkedCurves
