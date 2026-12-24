import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! A uniform unit on equally weighted original coordinates acts trivially on Proj. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {G : ℕ → σ} [GradedRing G] (f : G →+*ᵍ G) (c : Aˣ) {d : ℕ}
    (hScale : ∀ k (z : A), z ∈ G (k • d) → f z = (c : A) ^ k * z)

include hScale in
omit [AddSubgroupClass σ A] [GradedRing G] in
private theorem scale_generator {s : A} (hs : s ∈ G d) : f s = (c : A) * s := by
  simpa only [one_nsmul, pow_one] using hScale 1 s (by simpa only [one_nsmul] using hs)

include c hScale in
private theorem scalar_awayMap {s : A} (hs : s ∈ G d) :
    (awayMap G hs (mul_comm s (f s))).comp (Away.map f s) =
      awayMap G (f.map_mem hs) (rfl : s * f s = s * f s) := by
  apply RingHom.ext
  intro y
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective G hs y
  have hnum : f a * s ^ k = a * (f s) ^ k := by
    rw [hScale k a ha, scale_generator f c hScale hs, mul_pow]
    ac_rfl
  simp only [RingHom.comp_apply, Away.map_mk, awayMap_mk]
  apply (HomogeneousLocalization.ext_iff_val _ _).mpr
  simp only [Away.val_mk, hnum]
  rfl

include c hScale

set_option maxHeartbeats 1000000 in
-- The two original homogeneous localization maps use the same product denominator.
/-- Scaling by a common unit in each degree induces the identity on the actual Proj. -/
theorem actualProjMap_eq_id_of_commonWeightScalar (hd : 0 < d)
    (hf : irrelevant G ≤ (irrelevant G).map f) {ι : Type} (s : ι → A)
    (hs : ∀ i, s i ∈ G d)
    (hCover : ∀ x : Proj G, ∃ i, x ∈ Proj.basicOpen G (s i)) :
    Proj.map f hf = 𝟙 (Proj G) := by
  let t (i : ι) := f (s i)
  let w (i : ι) := s i * t i
  have ht (i : ι) : t i ∈ G d := f.map_mem (hs i)
  have hw (i : ι) : w i ∈ G (d + d) := SetLike.mul_mem_graded (hs i) (ht i)
  have hd' : 0 < d + d := Nat.lt_of_lt_of_le hd (Nat.le_add_right d d)
  let j (i : ι) := Proj.awayι G (w i) (hw i) hd'
  have hC (x : Proj G) : ∃ i, x ∈ Set.range (j i) := by
    obtain ⟨i, hi⟩ := hCover x
    have hUnit : x ∈ Proj.basicOpen G (c : A) := by
      rw [Proj.mem_basicOpen]
      change (c : A) ∉ x.asHomogeneousIdeal.toIdeal
      exact Ideal.notMem_of_isUnit _ c.isUnit
    have hi' : x ∈ Proj.basicOpen G (t i) := by
      change x ∈ Proj.basicOpen G (f (s i))
      rw [scale_generator f c hScale (hs i), Proj.basicOpen_mul]
      exact ⟨hUnit, hi⟩
    refine ⟨i, ?_⟩
    change x ∈ (Proj.awayι G (w i) (hw i) hd').opensRange
    rw [Proj.opensRange_awayι]
    change x ∈ Proj.basicOpen G (s i * t i)
    rw [Proj.basicOpen_mul]
    exact ⟨hi, hi'⟩
  let U : (Proj G).OpenCover := Scheme.Cover.mkOfCovers ι
    (fun i => Spec (CommRingCat.of (Away G (w i)))) j hC (fun _ => inferInstance)
  apply U.hom_ext
  intro i
  let ls : Away G (s i) →+* Away G (w i) := awayMap G (ht i) rfl
  let lt : Away G (t i) →+* Away G (w i) := awayMap G (hs i) (mul_comm _ _)
  have hS : Spec.map (CommRingCat.ofHom ls) ≫ Proj.awayι G (s i) (hs i) hd = j i :=
    Proj.SpecMap_awayMap_awayι G (hs i) hd (ht i) rfl
  have hT : Spec.map (CommRingCat.ofHom lt) ≫ Proj.awayι G (t i) (ht i) hd = j i :=
    Proj.SpecMap_awayMap_awayι G (ht i) hd (hs i) (mul_comm _ _)
  have hRing : lt.comp (Away.map f (s i)) = ls := scalar_awayMap f c hScale (hs i)
  have hAway : Proj.awayι G (t i) (ht i) hd ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (Away.map f (s i))) ≫ Proj.awayι G (s i) (hs i) hd :=
    Proj.awayι_comp_map f hf hd _ (hs i)
  change j i ≫ Proj.map f hf = j i ≫ 𝟙 _
  rw [Category.comp_id]
  calc
    j i ≫ Proj.map f hf =
        (Spec.map (CommRingCat.ofHom lt) ≫ Proj.awayι G (t i) (ht i) hd) ≫
          Proj.map f hf := by rw [hT]
    _ = Spec.map (CommRingCat.ofHom (lt.comp (Away.map f (s i)))) ≫
        Proj.awayι G (s i) (hs i) hd := by
      rw [Category.assoc, hAway, ← Spec.map_comp_assoc]
      rfl
    _ = j i := by rw [hRing, hS]

end WP.AlgebraicGeometry.MarkedCurves
