import Papers.WP.Proof.External.Classical.ActualFramedPencilPowers

/-! High twists of the original inverse lines control all mixed directions.
The vanishing threshold can depend on the two exponents. -/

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


def PrimitiveVanish (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules) (d : ℕ) : Prop :=
  ∀ b c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j < d →
    Subsingleton (actualNativeAffineModuleCohomology q
      ((powerStep P n).obj ((grid L M b c).obj (unit W))) (j + 1))

theorem vanish_iso (q : W ⟶ Spec (CommRingCat.of K)) (e : F ≅ G) (j : ℕ)
    (h : Subsingleton (actualNativeAffineModuleCohomology q F j)) :
    Subsingleton (actualNativeAffineModuleCohomology q G j) := by
  let _ := structureHasExt W
  let f := (SheafOfModules.toSheaf W.ringCatSheaf).mapIso e
  have hi : Function.Injective (nativeMap q e.inv j) := by
    apply Function.LeftInverse.injective (g := nativeMap q e.hom j)
    intro x
    change Sheaf.H.map f.hom j (Sheaf.H.map f.inv j x) = x
    rw [← Sheaf.H.map_comp_apply, f.inv_hom_id, Sheaf.H.map_id_apply]
  exact hi.subsingleton

theorem eventually_triangle {p : ℕ → ℕ → ℕ → Prop}
    (h : ∀ b c, ∀ᶠ n : ℕ in atTop, p n b c) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ b c : ℕ, b + c ≤ d → p n b c := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ b ∈ Finset.range (d + 1),
      ∀ c ∈ Finset.range (d + 1), p n b c :=
    (eventually_all_finset _).mpr fun b _ => (eventually_all_finset _).mpr fun c _ => h b c
  filter_upwards [hh] with n hn
  intro b c hbc
  exact hn b (Finset.mem_range.mpr (by omega)) c (Finset.mem_range.mpr (by omega))

theorem PrimitiveVanish.ray_vanish (h : PrimitiveVanish q P L M d)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) (m s : ℕ) :
    ∀ᶠ n : ℕ in atTop, AmbientVanish q P (ray L M m s) (ray L M 0 s) n d := by
  have he := eventually_triangle (p := fun n b c => ∀ j : ℕ, j < d →
    Subsingleton (actualNativeAffineModuleCohomology q ((powerStep P n).obj
      ((grid L M (s * b * m) (s * b + s * c)).obj (unit W))) (j + 1)))
    (fun _ _ => h _ _) d
  filter_upwards [he] with n hn
  intro b c hbc j hj
  exact vanish_iso q ((powerStep P n).mapIso (ray_grid hl hm m s b c).some.symm) _
    (hn b c hbc j (by omega))

end Bivariate
end WP.NefFoundations
