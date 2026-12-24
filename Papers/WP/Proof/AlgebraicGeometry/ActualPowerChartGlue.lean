import Papers.WP.Proof.AlgebraicGeometry.ActualPowerChartOverlap

/-! Glue a map of linear systems on a fixed covering collection of
denominators. Only the target ratios need to generate the chart rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R T A B I : Type} [CommRing R] [CommRing T] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra T B] {G : ℕ → Submodule R A} [GradedAlgebra G]
    {H : ℕ → Submodule T B} [GradedAlgebra H] {d : ℕ}

private abbrev sc (G : ℕ → Submodule R A) [GradedAlgebra G] (s : A) :=
  (fromZeroRingHom G (Submonoid.powers s)).comp (algebraMap R (G 0))

private abbrev inc (x : G d) (hd : 0 < d) := Proj.awayι G x.val x.property hd

private abbrev patch (hd : 0 < d) (s : G d) (t : H d)
    (f : Away G s.val →+* Away H t.val) :=
  Spec.map (CommRingCat.ofHom f) ≫ inc s hd

variable (hd : 0 < d) (ρ : R →+* T) (v : G d → H d)

set_option maxHeartbeats 900000 in
-- Use the actual pullback of the two open immersions.
private theorem compatible (s t : G d)
    (f : Away G s.val →+* Away H (v s).val)
    (g : Away G t.val →+* Away H (v t).val)
    (gen : actualPowerRatioGenerates t.property)
    (hf : f.comp (sc G s.val) = (sc H (v s).val).comp ρ)
    (hg : g.comp (sc G t.val) = (sc H (v t).val).comp ρ)
    (ef : ∀ x, f (actualPowerRatio s.property x) = actualPowerRatio (v s).property (v x))
    (eg : ∀ x, g (actualPowerRatio t.property x) = actualPowerRatio (v t).property (v x)) :
    pullback.fst (inc (v s) hd) (inc (v t) hd) ≫ patch hd s (v s) f =
      pullback.snd (inc (v s) hd) (inc (v t) hd) ≫ patch hd t (v t) g := by
  let a := awayMap H (v t).property (rfl : (v s).val * (v t).val = (v s).val * (v t).val)
  let b := awayMap H (v s).property (mul_comm (v s).val (v t).val)
  have h₁ : (a.comp f).comp (sc G s.val) = (b.comp g).comp (sc G t.val) := by
    apply RingHom.ext
    intro r
    have hfr : f (sc G s.val r) = sc H (v s).val (ρ r) := DFunLike.congr_fun hf r
    have hgr : g (sc G t.val r) = sc H (v t).val (ρ r) := DFunLike.congr_fun hg r
    change a (f (sc G s.val r)) = b (g (sc G t.val r))
    rw [hfr, hgr]
    simp only [a, b, sc, RingHom.comp_apply, awayMap_fromZeroRingHom]
  have h₂ : IsUnit ((a.comp f) (actualPowerRatio s.property t)) := by
    rw [RingHom.comp_apply, ef]
    exact actualPowerRatio_isUnit (v s).property (v t).property hd
  have h₃ (x : G d) :
      (a.comp f) (actualPowerRatio s.property t) * (b.comp g) (actualPowerRatio t.property x) =
        (a.comp f) (actualPowerRatio s.property x) := by
    simp only [RingHom.comp_apply, ef, eg]
    exact actualPowerRatio_overlap (v s).property (v t).property (v x)
  have h := actualPowerRatio_compare s.property t.property hd (a.comp f) (b.comp g)
    gen h₁ h₂ h₃
  let e := Proj.pullbackAwayιIso H (v s).property hd (v t).property hd rfl
  apply (cancel_epi e.inv).mp
  unfold e patch inc
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  exact h

/-- Actual chart formulas for the map of projective spectra defined by a
linear system over a possibly different coefficient ring. -/
theorem exists_actualPowerChartGlue (s : I → G d)
    (hc : ∀ y : Proj H, ∃ i, y ∈ Proj.basicOpen H (v (s i)).val)
    (gen : ∀ i, actualPowerRatioGenerates (s i).property)
    (f : ∀ i, Away G (s i).val →+* Away H (v (s i)).val)
    (hf : ∀ i, (f i).comp (sc G (s i).val) = (sc H (v (s i)).val).comp ρ)
    (he : ∀ i x, f i (actualPowerRatio (s i).property x) =
      actualPowerRatio (v (s i)).property (v x)) :
    ∃ p : Proj H ⟶ Proj G, ∀ i, inc (v (s i)) hd ≫ p = patch hd (s i) (v (s i)) (f i) := by
  have hcov (y : Proj H) : ∃ i, y ∈ Set.range (inc (v (s i)) hd) := by
    obtain ⟨i, hi⟩ := hc y
    refine ⟨i, ?_⟩
    change y ∈ (Proj.awayι H _ (v (s i)).property hd).opensRange
    rw [Proj.opensRange_awayι]
    exact hi
  let U : (Proj H).OpenCover := Scheme.Cover.mkOfCovers I
    (fun i => Spec (CommRingCat.of (Away H (v (s i)).val)))
    (fun i => inc (v (s i)) hd) hcov (fun _ => inferInstance)
  let a (i : I) := patch hd (s i) (v (s i)) (f i)
  have ha (i j : I) : pullback.fst (U.f i) (U.f j) ≫ a i =
      pullback.snd (U.f i) (U.f j) ≫ a j :=
    compatible hd ρ v (s i) (s j) (f i) (f j) (gen j) (hf i) (hf j) (he i) (he j)
  exact ⟨U.glueMorphisms a ha, U.ι_glueMorphisms a ha⟩

end WP.AlgebraicGeometry.MarkedCurves
