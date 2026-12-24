import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSignedCentres
import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeTotal

/-! Evaluate a regular function on an arbitrary open along a parameter disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D : Disk p) {x : ℂ} {U V : X.Opens}


open scoped Classical in
def readOn (t : Γ(X, U)) (z : ℂ) : ℂ :=
  if h : ⊤ ≤ D.point z ⁻¹ᵁ U then actualMarkedOpenEvaluation (D.point z) U h t else 0

theorem readOn_eq (t : Γ(X, U)) (h : ⊤ ≤ D.point x ⁻¹ᵁ U) :
    D.readOn t x = actualMarkedOpenEvaluation (D.point x) U h t := by
  rw [readOn,dite_eq_left h]

theorem liftOn (hx : x ∈ closedBall (0 : ℂ) D.r) (h : ⊤ ≤ D.point x ⁻¹ᵁ U) :
    ∃ b : Model 1 → Point U, AnalyticPoints b (D.coord x) ∧
      ∀ᶠ z in 𝓝 x, b (D.coord z) ≫ U.ι = D.point z := by
  have hs : Set.range (D.point x) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t,rfl⟩
    exact h (show t ∈ (⊤ : (k).Opens) from trivial)
  let y := IsOpenImmersion.lift U.ι (D.point x) hs
  have hy : D.A.point (D.coord x) ≫ D.j = y ≫ U.ι ≫ 𝟙 _ := by
    rw [Category.comp_id,IsOpenImmersion.lift_fac]
    rfl
  obtain ⟨V,hV,l,r,b,hl,hb,hb'⟩ := Position.immersed_lift D.j (𝟙 _) U.ι
    (D.A.analytic _ (D.inside _ hx)) (Eventually.of_forall fun z => ⟨_,(Category.comp_id _).symm⟩)
    y hy
  rw [Category.comp_id] at hl
  refine ⟨fun z => b z ≫ r,hb.comp r,?_⟩
  filter_upwards [D.coord_analytic.continuousAt.eventually hb'] with z hz
  change (b (D.coord z) ≫ r) ≫ U.ι = D.A.point (D.coord z) ≫ D.j
  rw [Category.assoc,← hl,← Category.assoc,hz]

theorem on_open (hx : x ∈ closedBall (0 : ℂ) D.r) (h : ⊤ ≤ D.point x ⁻¹ᵁ U) :
    ∀ᶠ z in 𝓝 x, ⊤ ≤ D.point z ⁻¹ᵁ U := by
  obtain ⟨b,_,hb⟩ := D.liftOn hx h
  filter_upwards [hb] with z hz
  rw [← hz]
  simp

theorem analytic_readOn (t : Γ(X, U)) (hx : x ∈ closedBall (0 : ℂ) D.r)
    (h : ⊤ ≤ D.point x ⁻¹ᵁ U) : AnalyticAt ℂ (D.readOn t) x := by
  obtain ⟨b,ha,hb⟩ := D.liftOn hx h
  have ha' := (show RegularNear _ (D.coord x) from ha).self_of_nhds (U.topIso.inv t)
  refine (ha'.comp D.coord_analytic).congr ?_
  filter_upwards [hb,D.on_open hx h] with z hz he
  rw [D.readOn_eq t he,actualMarkedOpenEvaluation_factorization _ _ _ _ hz]
  rfl

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
