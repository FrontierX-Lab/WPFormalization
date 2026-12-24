import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchLiftedChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDiskNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerRationalFrameNaturality

/-! Evaluation of original regular functions in the lifted chart is
analytic at every point of the closed disk in the corresponding open. -/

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

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

variable {T : Scheme.{0}} (p : T ⟶ (P.family j).base)
    (s : Model d → Point T)
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "t" => lifted D R hx p s hs

open scoped Classical in
def reading {M : Scheme.{0}} (U : M.Opens) (a : Γ(M,U)) (b : Point M) : ℂ :=
  if h : ⊤ ≤ b ⁻¹ᵁ U then actualMarkedOpenEvaluation b U h a else 0

theorem reading_eq {M : Scheme.{0}} {U : M.Opens} (a : Γ(M,U)) {b : Point M}
    (h : ⊤ ≤ b ⁻¹ᵁ U) :
    reading U a b = actualMarkedOpenEvaluation b U h a := by
  rw [reading,dite_eq_left h]

variable [IsOpenImmersion p] {z : ℂ}
    {U : (pullback (P.family j).family.prestable.projection p).Opens}

theorem lifted_open (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (h : ⊤ ≤ (t) (D.a z) ⁻¹ᵁ U) :
    ∀ᶠ v in 𝓝 (D.a z), ⊤ ≤ (t) v ⁻¹ᵁ U := by
  have h₀ := D.lifted_near R hx p s hs hz
  have hsub : Set.range ((t) (D.a z)) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨a,rfl⟩
    exact h (show a ∈ (⊤ : Scheme.Opens k) from trivial)
  let b := IsOpenImmersion.lift U.ι ((t) (D.a z)) hsub
  have hb : b ≫ U.ι ≫ pullback.fst pr p = D.observed R hx (D.a z) := by
    rw [← Category.assoc, show b ≫ U.ι = _ from IsOpenImmersion.lift_fac _ _ _]
    exact h₀.self_of_nhds.1
  obtain ⟨g,_,hg⟩ := D.observed_lift R hx _ hz b hb
  filter_upwards [h₀,hg] with v hv he
  have h' : (t) v = g v ≫ U.ι := by
    apply (cancel_mono (pullback.fst pr p)).mp
    rw [Category.assoc,he,hv.1]
  rw [h']
  simp

theorem reading_analytic (a : Γ(pullback pr p,U)) (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (h : ⊤ ≤ (t) (D.a z) ⁻¹ᵁ U) :
    AnalyticAt ℂ (fun v => reading U a ((t) v)) (D.a z) := by
  have h₀ := D.lifted_near R hx p s hs hz
  apply (D.readSection_analytic R hx (pullback.fst pr p) a hz _ h₀.self_of_nhds.1 h).congr
  filter_upwards [h₀,D.lifted_open R hx p s hs hz h] with v hv he
  rw [D.readSection_eq R hx (pullback.fst pr p) a _ hv.1 he,reading_eq a he]

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
