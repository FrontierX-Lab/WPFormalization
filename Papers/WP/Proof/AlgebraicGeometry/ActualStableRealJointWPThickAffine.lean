import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickReading

/-! The trinion test expressed in an arbitrary marked analytic disk. -/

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



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback


variable (C : StableMarkedCurveFamily k 0 3) (A : Family 0 (n + 1))
    [IsAffine A.base] [IsReduced A.base] (x : Point A.base)

open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.Pullback
open Fibre.MarkDisk StableReal.Joint StableReal.Joint.Surface
open Deligne Deligne.Sections Deligne.Retained Deligne.Retained.Valuation

variable (X : StableMarkedCurveFamily k g (n + 1)) (Z : AtMark X)
    (u : X.prestable.curve ⟶ C.prestable.curve)
    (h : X.prestable.marks 0 ≫ u = 𝟙 k ≫ C.prestable.marks 0)
    (a : Retained.Chart C 0) (b : Retained.Chart X 0)
    (s : unit k ≅ markedCotangent C 0) (r : unit k ≅ markedCotangent X 0)

local notation "σ" => C.prestable.marks 0
local notation "τ" => X.prestable.marks 0
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))

open scoped Manifold
open Sphere Filter Metric
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable [Smooth C.prestable.projection]

local notation "ε" => actualMarkedOpenEvaluation
local notation "F" => Derivative.image (σ) (τ) s u (𝟙 k) h

variable (φ : ℂ → ℂ) (hd : DifferentiableAt ℂ φ 0)
    (hφ : ∀ᶠ w in 𝓝 0, ∃ h : ⊤ ≤ (loc h₃ C false w).point ⁻¹ᵁ a.U.val,
      φ w = ε (loc h₃ C false w).point a.U.val h a.t)
    (t : ℂ → ℂ) (ht : DifferentiableAt ℂ t 0) (ht₀ : t 0 = 0)
    (ht' : ∀ᶠ z in 𝓝 0, Z.D.point z ≫ u = (loc h₃ C false (t z)).point)


include ht ht₀ ht' hd hφ in
theorem affine_scalar :
    ∃ b : Retained.Chart X 0,
      deriv φ 0 * deriv t 0 * (a.psiUnit s : ℂ) =
        e₀ (unitCoefficient ((F) ≫ r.inv)) * Z.frameValue b r := by
  have hi : (τ) ⁻¹ᵁ (u ⁻¹ᵁ a.U.val) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage,h,Category.id_comp]
    exact a.contains
  obtain ⟨b,hb⟩ := Retained.Chart.inside X 0 _ hi
  let v : Γ(X.prestable.curve, b.U.val) := u.appLE _ _ hb a.t
  have hv : φ ∘ t =ᶠ[𝓝 0] Z.D.readOn v := by
    have hm := ht.continuousAt.tendsto
    rw [ht₀] at hm
    filter_upwards [hm.eventually hφ,ht',Z.D.on_open (mem_closedBall_self Z.D.pos.le)
      (Z.inside b)] with z hz hz' he
    obtain ⟨l,hl⟩ := hz
    rw [Function.comp_apply,hl,Z.D.readOn_eq v he]
    refine Eq.trans ?_ (congrArg (e₀) (ConcreteCategory.congr_hom
      ((Z.D.point z).appLE_comp_appLE u a.U.val b.U.val ⊤ hb he) a.t)).symm
    change _ = ε (Z.D.point z ≫ u) _ _ _
    congr 2
    exact hz'.symm
  have hd' : DifferentiableAt ℂ φ (t 0) := ht₀.symm ▸ hd
  have he := hv.deriv_eq
  rw [deriv_comp 0 hd' ht,ht₀] at he
  refine ⟨b,?_⟩
  rw [he]
  exact read_scalar C X Z u h a b s r hb

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
