import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkedOrders

/-! The germ of the moving cotangent section times a canonical differential. -/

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


namespace Orders

open SignedDegree Deligne.Adjunction

attribute [local instance] separated

local notation "X" => C.prestable.curve

variable {j : C.prestable.curve}
    (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)



open Pieces.Moving.Radial
variable [Smooth C.prestable.projection] (D : Patch F C)

local notation "Ω" => Deligne.Adjunction.atlas C
local notation "m" => System.mass (C := C) (location B) (amount B) (D.disk.point 0)

def hasOrder : Prop :=
  ∀ r : X, (⊤ ≤ D.disk.point 0 ⁻¹ᵁ ((Ω) r).originalOpen) →
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      D.scalar r =ᶠ[𝓝 0] fun z => v z * z ^ marked (C := C) (D.disk.point 0)

theorem extend_unit {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, u z ≠ 0) ∧ u =ᶠ[𝓝 0] f := by
  obtain ⟨b,hb,he,hl⟩ := Transverse.shrink_disk
    (ha.eventually_analyticAt.and (ha.continuousAt.eventually_ne hn))
  refine ⟨f ∘ b,?_,fun z => (hl z).2,he.fun_comp f⟩
  rw [contDiff_iff_contDiffAt]
  exact fun z => ((hl z).1.contDiffAt.restrict_scalars ℝ).comp z hb.contDiffAt

theorem product_expression (ho : hasOrder D) :
    ∃ (r : X) (u : ℂ → ℂ), ContDiff ℝ ∞ u ∧ (∀ z, u z ≠ 0) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (⊤ ≤ D.disk.point z ⁻¹ᵁ ((Ω) r).originalOpen) ∧
        AnalyticAt ℂ (D.scalar r) z ∧ (z ≠ 0 →
          (⊤ ≤ D.disk.point z ⁻¹ᵁ ((Ω) j).originalOpen) ∧
          D.scalar r z * D.disk.ratio Ω r j z = localSection u m z) := by
  obtain ⟨r,f,hr,hf,hf₀,hg⟩ := D.disk.local_expression B
  obtain ⟨v,hv,hv₀,he⟩ := ho r hr
  have hs : AnalyticAt ℂ (D.scalar r) 0 := (hv.mul (analyticAt_id.pow _)).congr he.symm
  obtain ⟨u,hu,h₀,ht⟩ := extend_unit (hv.mul hf) (mul_ne_zero hv₀ hf₀)
  refine ⟨r,u,hu,h₀,?_⟩
  filter_upwards [D.disk.on_open (mem_closedBall_self D.disk.pos.le) hr,
    hs.eventually_analyticAt,he,ht,hg] with z hz ha he' ht' hh
  refine ⟨hz,ha,fun hn => ⟨(hh hn).1,?_⟩⟩
  rw [he',(hh hn).2,mass_eq,localSection,localSection,ht',zpow_add₀ hn,zpow_natCast]
  simp only [Pi.mul_apply]
  ring

end Orders

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
