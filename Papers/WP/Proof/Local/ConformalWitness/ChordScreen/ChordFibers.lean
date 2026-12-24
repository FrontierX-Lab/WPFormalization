import Papers.WP.Proof.Local.ConformalWitness.ChordScreen.ChordReparametrization

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ChordScreen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.BasedLoops

/-- Full original affine-Klein self fibers, derived through the TRUE chosen
interval homeomorphism from complete actual arclength fibers. -/
theorem axis_chord_self_fibers (Gamma : SurfaceGroup) (a : PSL2) (c : ℝ → ℍ)
    (hc : Isometry c) (P : ℝ) (hp : 0 < P) (h0 : c 0 = UpperHalfPlane.I)
    (ht : ∀ r : ℝ, a • c r = c (r + P))
    (hs : ∀ x y : ℝ, x ∈ Icc 0 P → y ∈ Icc 0 P →
      projection Gamma (c x) = projection Gamma (c y) →
      x = y ∨ (x = 0 ∧ y = P) ∨ (x = P ∧ y = 0)) :
    parameterFibers Gamma selfAllowed a a := by
  obtain ⟨e, he0, he1, hg, _⟩ := exists_axis_chord_homeomorph a c hc P hp h0 ht
  have hz (s : unitInterval) (h : (e s : ℝ) = 0) : s = 0 := by
    apply e.injective
    apply Subtype.ext
    simpa only [he0] using h
  have ho (s : unitInterval) (h : (e s : ℝ) = P) : s = 1 := by
    apply e.injective
    apply Subtype.ext
    simpa only [he1] using h
  intro s t he
  have he' : projection Gamma (c (e s)) = projection Gamma (c (e t)) := by
    rw [hg, hg]
    exact he
  rcases hs (e s) (e t) (e s).property (e t).property he' with h | h | h
  · exact Or.inl (e.injective (Subtype.ext h))
  · exact Or.inr (Or.inl (Prod.ext (hz s h.1) (ho t h.2)))
  · exact Or.inr (Or.inr (Prod.ext (ho s h.1) (hz t h.2)))

/-- Full original affine-Klein CROSS fibers on the SAME original quotient;
no contact is discarded or replaced by a graph-label condition. -/
theorem axis_chord_cross_fibers (Gamma : SurfaceGroup) (a b : PSL2) (c d : ℝ → ℍ)
    (hc : Isometry c) (hd : Isometry d) (P Q : ℝ) (hp : 0 < P) (hq : 0 < Q)
    (hc0 : c 0 = UpperHalfPlane.I) (hd0 : d 0 = UpperHalfPlane.I)
    (htc : ∀ r : ℝ, a • c r = c (r + P)) (htd : ∀ r : ℝ, b • d r = d (r + Q))
    (hs : ∀ x y : ℝ, x ∈ Icc 0 P → y ∈ Icc 0 Q →
      projection Gamma (c x) = projection Gamma (d y) →
      (x = 0 ∨ x = P) ∧ (y = 0 ∨ y = Q)) :
    parameterFibers Gamma crossAllowed a b := by
  obtain ⟨e, he0, he1, heg, _⟩ := exists_axis_chord_homeomorph a c hc P hp hc0 htc
  obtain ⟨f, hf0, hf1, hfg, _⟩ := exists_axis_chord_homeomorph b d hd Q hq hd0 htd
  have heEnds (s : unitInterval) (h : (e s : ℝ) = 0 ∨ (e s : ℝ) = P) : s = 0 ∨ s = 1 := by
    rcases h with h | h
    · left; apply e.injective; apply Subtype.ext; simpa only [he0] using h
    · right; apply e.injective; apply Subtype.ext; simpa only [he1] using h
  have hfEnds (s : unitInterval) (h : (f s : ℝ) = 0 ∨ (f s : ℝ) = Q) : s = 0 ∨ s = 1 := by
    rcases h with h | h
    · left; apply f.injective; apply Subtype.ext; simpa only [hf0] using h
    · right; apply f.injective; apply Subtype.ext; simpa only [hf1] using h
  intro s t he
  have he' : projection Gamma (c (e s)) = projection Gamma (d (f t)) := by
    rw [heg, hfg]
    exact he
  obtain ⟨hs', ht'⟩ := hs (e s) (f t) (e s).property (f t).property he'
  exact ⟨heEnds s hs', hfEnds t ht'⟩

end WP.V5.Local.ConformalWitness.ChordScreen
