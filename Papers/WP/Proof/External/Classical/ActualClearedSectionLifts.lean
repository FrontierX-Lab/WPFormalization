import Papers.WP.Proof.External.Classical.ActualSectionChainClosedDivisor

/-! Local lifting after multiplying by a section power yields actual
surjectivity on native sections in all sufficiently high degrees. -/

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


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


namespace System

variable (V : System K ι)

def advance (i : ι) (n : ℕ) : ∀ k : ℕ, V.obj n → V.obj (n + k)
  | 0 => id
  | k + 1 => fun v => V.step (n + k) i (advance i n k v)

theorem mem_iterate (i : ι) (n k : ℕ) (v : V.obj n) (D : V.Pieces) :
    v ∈ (V.divide i)^[k] D n ↔ V.advance i n k v ∈ D (n + k) := by
  induction k generalizing D with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    rfl

end System

variable (hp : HasUnitFrames P) (p : ι → (lineDual P ⟶ unit W))

theorem section_high_onto [Finite ι] (g : F ⟶ G)
    (h : (sectionSystem q hp p G).ChainCondition)
    (hc : ∀ (i : ι) (n : ℕ) (v : globalSpace q ((powerStep P n).obj G)),
      ∃ (k : ℕ) (w : globalSpace q ((powerStep P (n + k)).obj F)),
        nativeMap q ((powerStep P (n + k)).map g) 0 w =
          (sectionSystem q hp p G).advance i n k v) :
    ∀ᶠ n : ℕ in Filter.atTop, Function.Surjective (nativeMap q ((powerStep P n).map g) 0) := by
  apply (sectionComparison q hp p g).high_onto h
  intro i n v
  obtain ⟨k, w, hw⟩ := hc i n v
  exact ⟨k, (System.mem_iterate _ _ _ _ _ _).mpr ⟨w, trivial, hw⟩⟩

theorem section_high_difference [Finite ι] (f : H ⟶ F) (g : F ⟶ G)
    (z : f ≫ g = 0) (hs : (ShortComplex.mk f g z).ShortExact)
    (h : (sectionSystem q hp p G).ChainCondition)
    (hf : ∀ᶠ n : ℕ in Filter.atTop, Module.Finite K (globalSpace q ((powerStep P n).obj F)))
    (hc : ∀ (i : ι) (n : ℕ) (v : globalSpace q ((powerStep P n).obj G)),
      ∃ (k : ℕ) (w : globalSpace q ((powerStep P (n + k)).obj F)),
        nativeMap q ((powerStep P (n + k)).map g) 0 w =
          (sectionSystem q hp p G).advance i n k v) :
    ∀ᶠ n : ℕ in Filter.atTop, hilbert q P G n = hilbert q P F n - hilbert q P H n := by
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hp.affine_cover
  filter_upwards [section_high_onto hp p g h hc, hf] with n hn hn'
  let S := ShortComplex.mk f g z
  let R := S.map (powerStep P n)
  have he := global_rank_step q R (powerStep_shortExact P O ho e n S hs) hn'
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective (nativeMap q R.g 0) from hn),
    finrank_top] at he
  have hh : hilbert q P F n = hilbert q P H n + hilbert q P G n :=
    (congrArg (Nat.cast : ℕ → ℝ) he).trans (Nat.cast_add _ _)
  rw [hh, add_sub_cancel_left]

end GradedSections
end WP.NefFoundations
