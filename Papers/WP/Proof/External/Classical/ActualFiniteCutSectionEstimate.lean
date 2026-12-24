import Papers.WP.Proof.External.Classical.ActualInterpolationPersistence

/-! Counting global sections on a surface by interpolation at finitely many points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


variable {K : Type} [Field K] {T : Scheme.{0}} (q : T ⟶ Spec (CommRingCat.of K))
    (L : T.Modules) {A B C : T.Modules}

local notation "N" => lineStep L
local notation "P" => powerStep L

/-- One degree suffices. The second section is an actual frame on the finite
scheme and need not trivialize the line anywhere else. -/
def Interpolates (r : A ⟶ B) : Prop :=
  (∃ n : ℕ, Function.Surjective (towerMap q L r n)) ∧
  ∃ (f : A ⟶ (N).obj A) (e : B ≅ (N).obj B), r ≫ e.hom = f ≫ (N).map r

variable {ι : Type} (O : ι → T.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))

include hO F in
private theorem tower_step_count (k : C ⟶ A) (r : A ⟶ B) (w : k ≫ r = 0)
    (h : (ShortComplex.mk k r w).ShortExact) (d : (N).obj C ≅ A)
    (j : ℕ) (ha : Module.Finite K (globalSpace q ((P j).obj A)))
    (hb : Module.Finite K (globalSpace q ((P (j + 1)).obj B))) :
    Module.Finite K (globalSpace q ((P (j + 1)).obj A)) ∧
    Module.finrank K (globalSpace q ((P (j + 1)).obj A)) =
      Module.finrank K (globalSpace q ((P j).obj A)) +
      Module.finrank K (towerMap q L r (j + 1)).range := by
  let S := (ShortComplex.mk k r w).map (P (j + 1))
  have hs := powerStep_shortExact L O hO F (j + 1) (ShortComplex.mk k r w) h
  have seq : RestrictionSequence S.X₁ S.X₂ S.X₃ := ⟨S.f, S.g, S.zero, hs⟩
  let e : S.X₁ ≅ (P j).obj A := (P j).mapIso d
  have hm := (seq.sections_le (Module.Finite.equiv (globalIso q e).symm) hb).1
  have hr := global_rank_step q S hs hm
  rw [(globalIso q e).finrank_eq] at hr
  exact ⟨hm, hr⟩

include hO F in
/-- The kernel of restriction to the curve is a single inverse twist.
A moved member cuts a finite scheme on that curve. No cohomology in
positive degree appears in the input or in the estimate. -/
theorem finite_cut_lower (k : C ⟶ A) (r : A ⟶ B) (w : k ≫ r = 0)
    (h : (ShortComplex.mk k r w).ShortExact) (d : (N).obj C ≅ A)
    (Z : SurfacePointCut q) (p : B ⟶ pointSheaf Z)
    (f : A ⟶ (N).obj A) (g : B ⟶ (N).obj B) [Mono g]
    (sq : r ≫ g = f ≫ (N).map r) (hz : g ≫ (N).map p = 0)
    (he : Interpolates q L (r ≫ p)) (ha : Module.Finite K (globalSpace q A))
    (hb : ∀ j : ℕ, Module.Finite K (globalSpace q ((P j).obj B))) :
    ∃ v : ℝ, ∀ n : ℕ, Module.Finite K (globalSpace q ((P n).obj A)) ∧
      2 * (n : ℝ) * v + (Z.rank : ℝ) * n * (n + 1 : ℝ) ≤
        2 * (Module.finrank K (globalSpace q ((P n).obj A)) : ℝ) := by
  obtain ⟨⟨m, hm⟩, t, e, ht⟩ := he
  have hfin (j : ℕ) : Module.Finite K (globalSpace q ((P j).obj A)) := by
    induction j with
    | zero => exact ha
    | succ j ih => exact (tower_step_count q L O hO F k r w h d j ih (hb _)).1
  let a (j : ℕ) := Module.finrank K (globalSpace q ((P j).obj A))
  let b (j : ℕ) := Module.finrank K (towerMap q L r j).range
  have asucc (j : ℕ) : a (j + 1) = a j + b (j + 1) :=
    (tower_step_count q L O hO F k r w h d j (hfin _) (hb _)).2
  have bsucc (j : ℕ) (hj : m ≤ j) : b j + Z.rank ≤ b (j + 1) := by
    have hh := interpolation_stable q L (r ≫ p) t e ht m hm (j + 1) (Nat.le_succ_of_le hj)
    have hstep := interpolation_rank_step q L O hO F r p f g sq hz j hh (hb _)
    obtain ⟨z⟩ := powerStep_point L O hO F Z (j + 1)
    have heq := (globalIso q z).trans (nativePointFunctions Z)
    rw [heq.finrank_eq, Z.functions_finite_rank.2] at hstep
    exact hstep
  exact ⟨-(m : ℝ) * Z.rank, fun n =>
    ⟨hfin n, delayed_restriction_growth a b Z.rank m asucc bsucc n⟩⟩

end WP.NefFoundations.NativeCuts
