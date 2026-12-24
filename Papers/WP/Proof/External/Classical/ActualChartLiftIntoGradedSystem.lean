import Papers.WP.Proof.External.Classical.ActualDenseOpenTwistDetection

/-! Section lifting by clearing denominators on a detecting chart. -/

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


variable (q : W ⟶ Spec (CommRingCat.of K))
    (e : (lineDual P).over U ≅ (unit W).over U)

def readSection (F : W.Modules) (n : ℕ) (x : globalSpace q ((powerStep P n).obj F)) :
    Γ(F, U) := chartValue e F n (nativeSections q _ x)

theorem readSection_injective (h : Detects U F) (n : ℕ) :
    Function.Injective (readSection q e F n) := by
  intro x y hx
  exact (nativeSections q _).injective
    ((h.twist P n).top ((chartPower e F n).injective hx))

theorem readSection_map (g : F ⟶ G) (n : ℕ) (x : globalSpace q ((powerStep P n).obj F)) :
    readSection q e G n (nativeMap q ((powerStep P n).map g) 0 x) =
      Scheme.Modules.Hom.app g U (readSection q e F n x) := by
  unfold readSection
  rw [nativeSections_natural]
  exact chartValue_map e g n _

variable (hp : HasUnitFrames P) (p : ι → (lineDual P ⟶ unit W)) (i : ι)

theorem readSection_advance (he : (p i).over U = e.hom)
    (n k : ℕ) (x : globalSpace q ((powerStep P n).obj F)) :
    readSection q e F (n + k) ((sectionSystem q hp p F).advance i n k x) =
      readSection q e F n x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let y := (sectionSystem q hp p F).advance i n k x
    change readSection q e F (n + k + 1)
      (nativeMap q ((powerStep P (n + k)).map (mulSection (p i) F)) 0 y) = _
    unfold readSection
    refine (congrArg (chartValue e F (n + k + 1)) (nativeSections_natural q
      ((powerStep P (n + k)).map (mulSection (p i) F)) y)).trans ?_
    refine (chartValue_mul e F (p i) (n + k) _).trans ?_
    rw [chartRatio_one e (p i) he, one_smul]
    exact ih

def ChartLifts (g : F ⟶ G) : Prop :=
  ∀ v : Γ(G, U), ∃ (n : ℕ) (w : Γ((powerStep P n).obj F, ⊤)),
    Scheme.Modules.Hom.app g U (chartValue e F n w) = v

theorem chart_clears (he : (p i).over U = e.hom) (g : F ⟶ G)
    (hd : Detects U G) (hl : ChartLifts e g)
    (n : ℕ) (v : globalSpace q ((powerStep P n).obj G)) :
    ∃ (k : ℕ) (w : globalSpace q ((powerStep P (n + k)).obj F)),
      nativeMap q ((powerStep P (n + k)).map g) 0 w =
        (sectionSystem q hp p G).advance i n k v := by
  obtain ⟨m, w, hw⟩ := hl (readSection q e G n v)
  obtain ⟨x, rfl⟩ := (nativeSections q _).surjective w
  have hy : ∃ y : globalSpace q ((powerStep P (n + m)).obj F),
      readSection q e F (n + m) y = readSection q e F m x := by
    rw [Nat.add_comm]
    exact ⟨_, readSection_advance q e hp p i he m n x⟩
  obtain ⟨y, hy⟩ := hy
  refine ⟨m, y, readSection_injective q e hd _ ?_⟩
  rw [readSection_map, hy, readSection_advance q e hp p i he]
  exact hw

end GradedSections
end WP.NefFoundations
