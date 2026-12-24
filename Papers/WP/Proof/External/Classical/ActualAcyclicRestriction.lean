import Papers.WP.Proof.External.Classical.ActualCofinalLeadingCuts

/-! The amount of acyclicity needed at each grid entry drops after each
restriction. A single short exact sequence yields both descent and the rank change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}


structure Clear (q : W ⟶ Spec (CommRingCat.of K)) (F : W.Modules) (d : ℕ) : Prop where
  finite : Module.Finite K (globalSpace q F)
  vanish : ∀ j : ℕ, j < d → Subsingleton (actualNativeAffineModuleCohomology q F (j + 1))

theorem Clear.iso (h : Clear q F d) (e : F ≅ G) : Clear q G d := by
  let _ := structureHasExt W
  let f := (SheafOfModules.toSheaf W.ringCatSheaf).mapIso e
  have hi (i : ℕ) : Function.Injective (nativeMap q e.inv i) := by
    apply Function.LeftInverse.injective (g := nativeMap q e.hom i)
    intro x
    change Sheaf.H.map f.hom i (Sheaf.H.map f.inv i x) = x
    rw [← Sheaf.H.map_comp_apply, f.inv_hom_id, Sheaf.H.map_id_apply]
  let _ := h.finite
  refine ⟨Module.Finite.of_injective _ (hi 0), fun j hj => ?_⟩
  let _ := h.vanish j hj
  exact (hi (j + 1)).subsingleton

theorem Clear.quotient (hf : Clear q F (d + 1)) (hg : Clear q G d)
    (s : RestrictionSequence F G H) : Clear q H d := by
  obtain ⟨f, g, w, hs⟩ := s
  let S := ShortComplex.mk f g w
  let _ := hg.finite
  refine ⟨Module.Finite.of_surjective _ (global_onto q S hs (hf.vanish 0 (by omega))),
    fun j hj => ?_⟩
  let _ := hg.vanish j hj
  let _ := hf.vanish (j + 1) (by omega)
  have hon : Function.Surjective (nativeMap q g (j + 1)) :=
    fun y => (nativeMap_boundary_exact q S hs (j + 1) y).mp (Subsingleton.elim _ _)
  exact hon.subsingleton

def HighClear (q : W ⟶ Spec (CommRingCat.of K)) (P F : W.Modules) (d : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Clear q ((powerStep P n).obj F) d

theorem HighClear.iso (h : HighClear q P F d) (e : F ≅ G) : HighClear q P G d := by
  filter_upwards [h] with n hn
  exact hn.iso ((powerStep P n).mapIso e)

theorem HighClear.quotient (hp : HasUnitFrames P)
    (hf : HighClear q P F (d + 1)) (hg : HighClear q P G d)
    (s : RestrictionSequence F G H) :
    HighClear q P H d ∧ ∀ᶠ n : ℕ in atTop,
      hilbert q P H n = hilbert q P G n - hilbert q P F n := by
  constructor
  · obtain ⟨O, ho, _, ⟨e⟩⟩ := hp.affine_cover
    obtain ⟨f, g, w, hs⟩ := s
    let S := ShortComplex.mk f g w
    filter_upwards [hf, hg] with n hn hn'
    exact hn.quotient hn' ⟨_, _, (S.map (powerStep P n)).zero,
      powerStep_shortExact P O ho e n S hs⟩
  · filter_upwards [hf, hg] with n hn hn'
    exact hilbert_difference q hp s n hn'.finite (hn.vanish 0 (by omega))

end Bivariate
end WP.NefFoundations
